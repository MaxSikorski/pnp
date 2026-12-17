/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse
import PNP.LimitedReuse.GuessCheck
import PNP.ReuseMass.Args

/-!
# Fixed cofactors for a circuit cut at shared values

Mark the wires reachable from reused gates. A gate with two marked argument slots joins the
cut, even if both slots read the same wire. Each remaining expansion follows at most one
marked argument, so a single bit suffices to choose its cofactor.
-/

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse
open PNP.LimitedReuse.GuessCheck

variable {n : ℕ} (c : Circuit signature n 1)

private inductive Reached : Wire n c.size → Prop
  | seed (g) : g ∈ reusedGates c → Reached (.gate g)
  | along (g a) : Reached ((c.program.lines g).wires a) → Reached (.gate g)

open scoped Classical in
private noncomputable def marked (g : Fin c.size) : Finset (Args c g) :=
  Finset.univ.filter fun a => Reached c ((c.program.lines g).wires a)

private noncomputable def cuts : Finset (Fin c.size) :=
  Finset.univ.filter fun g => g ∈ reusedGates c ∨ 2 ≤ (marked c g).card

private theorem reached_gate (g : Fin c.size) :
    Reached c (.gate g) ↔ g ∈ reusedGates c ∨ (marked c g).Nonempty := by
  classical
  constructor
  · intro h
    cases h with
    | seed _ h => exact Or.inl h
    | along _ a h => exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  · rintro (h | ⟨a, h⟩)
    · exact .seed g h
    · exact .along g a (Finset.mem_filter.mp h).2

-- Count marked slots by their source. A marked gate outside the original reused set
-- can supply at most one slot. The output, if marked, only increases the supply.
private theorem card_cuts :
    (cuts c).card ≤ (reusedGates c).card + ∑ g ∈ reusedGates c, readCount c (.gate g) := by
  classical
  let used (g : Fin c.size) := if g ∉ reusedGates c ∧ Reached c (.gate g) then 1 else 0
  let bit (w : Wire n c.size) : ℕ := if Reached c w then 1 else 0
  have atWire (w : Wire n c.size) :
      bit w = ∑ g, (if w = .gate g then 1 else 0) * bit (.gate g) := by
    cases w with
    | input i =>
      have h : ¬ Reached c (.input i) := by intro h; cases h
      simp [bit, h]
    | gate j => simp [ite_mul]
  have total : (∑ r : Reader c, bit (source c r)) =
      ∑ g, readCount c (.gate g) * bit (.gate g) := by
    calc
      _ = ∑ r : Reader c, ∑ g, (if source c r = .gate g then 1 else 0) * bit (.gate g) :=
        Finset.sum_congr rfl fun r _ => atWire _
      _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, reader_count]
  have slots : (∑ g, (marked c g).card) ≤ ∑ r : Reader c, bit (source c r) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [marked, Finset.card_filter]
    exact Nat.le_add_right _ _
  have demand (g : Fin c.size) :
      (if g ∈ cuts c then 1 else 0) + used g ≤
        (if g ∈ reusedGates c then 1 else 0) + (marked c g).card := by
    by_cases hr : g ∈ reusedGates c
    · simp [cuts, used, hr]
    · by_cases h : (marked c g).Nonempty
      · have hp := Finset.card_pos.mpr h
        simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, used, reached_gate,
          hr, h, false_or, not_false_eq_true, ite_true, ite_false, zero_add]
        split <;> omega
      · simp [cuts, used, reached_gate, hr, Finset.not_nonempty_iff_eq_empty.mp h]
  have supply (g : Fin c.size) : readCount c (.gate g) * bit (.gate g) ≤
      (if g ∈ reusedGates c then readCount c (.gate g) else 0) + used g := by
    by_cases h : g ∈ reusedGates c
    · simp [bit, Reached.seed g h, used, h]
    · have hone : readCount c (.gate g) < 2 := by simpa [reusedGates] using h
      by_cases hw : Reached c (.gate g) <;> simp [used, bit, h, hw]
      omega
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun g _ => demand g)
  have hi := (slots.trans_eq total).trans (Finset.sum_le_sum fun g _ => supply g)
  simp only [Finset.sum_add_distrib] at lo hi
  have count (s : Finset (Fin c.size)) : (∑ g, if g ∈ s then 1 else 0) = s.card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [count, count] at lo
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hi
  omega

private noncomputable abbrev uniformCut (b : Bool) (w : Wire n c.size) :=
  cut c (cuts c) (fun _ => b) w

-- At a wire reached from the cut, one uniform bit reproduces the chosen guess.
-- At every other wire, either bit reproduces it.
private theorem cut_uniform (τ : cuts c → Bool) (w : Wire n c.size) :
    ∃ b : Bool, ∀ d : Bool, (Reached c w → d = b) →
      cut c (cuts c) τ w = uniformCut c d w := by
  classical
  induction w using c.program.wire_induction with
  | input i => exact ⟨false, fun d _ => by simp only [uniformCut, cut.eq_1]⟩
  | gate g ih =>
    by_cases hg : g ∈ cuts c
    · have reach : Reached c (.gate g) := by
        rcases (Finset.mem_filter.mp hg).2 with hr | hm
        · exact .seed g hr
        · exact (reached_gate c g).2 (Or.inr (Finset.card_pos.mp (by omega)))
      exact ⟨τ ⟨g, hg⟩, fun d h => by simp [uniformCut, cut_gate, hg, h reach]⟩
    · have hone : (marked c g).card ≤ 1 := by
        by_contra! h
        exact hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)
      choose value hvalue using ih
      have merge (b : Bool) (hb : ∀ a ∈ marked c g, value a = b) :
          ∀ d, (Reached c (.gate g) → d = b) →
            cut c (cuts c) τ (.gate g) = uniformCut c d (.gate g) := by
        intro d hd
        simp only [uniformCut, cut_gate, hg, ↓reduceDIte, expand]
        congr 1
        funext a
        exact hvalue a d fun ha =>
          (hd (.along g a ha)).trans (hb a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)).symm
      by_cases hm : (marked c g).Nonempty
      · obtain ⟨a, ha⟩ := hm
        exact ⟨value a, merge _ fun j hj => congrArg value (Finset.card_le_one.mp hone j hj a ha)⟩
      · exact ⟨false, merge _ fun j hj => (hm ⟨j, hj⟩).elim⟩

private noncomputable def gatePiece (g : Fin c.size) (v : Args c g → Bool) : Formula signature n :=
  .gate (c.program.lines g).op fun a => uniformCut c (v a) ((c.program.lines g).wires a)

private theorem expand_piece (τ : cuts c → Bool) (g : Fin c.size) :
    ∃ v, expand c (cuts c) τ g = gatePiece c g v := by
  choose value h using fun a => cut_uniform c τ ((c.program.lines g).wires a)
  exact ⟨value, congrArg (Formula.gate _) (funext fun a => h a _ fun _ => rfl)⟩

private abbrev Index := Bool ⊕ (Σ g : cuts c, Args c g.val → Bool)

private noncomputable def piece : Index c → Formula signature n
  | .inl b => uniformCut c b (c.outputs 0)
  | .inr ⟨g, v⟩ => gatePiece c g v

private theorem pieces_leaves :
    (∑ i, (piece c i).leafSize) ≤ 4 * (2 * c.size + 1) := by
  let τ : cuts c → Bool := fun _ => false
  let output := (cut c (cuts c) τ (c.outputs 0)).leafSize
  let cost (g : cuts c) := (expand c (cuts c) τ g.val).leafSize
  have hbranch := branch_leaves c (cuts c) τ (fun g hg => by
    rw [reader_count]
    have hr : g ∉ reusedGates c := fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩)
    have h : readCount c (.gate g) < 2 := by simpa [reusedGates] using hr
    omega)
  simp only [branch, Formula.leafSize_and, Formula.leafSize_andList, List.map_map,
    Finset.sum_map_toList, Function.comp_apply, checkGate_leaves] at hbranch
  have hout (b : Bool) : (piece c (.inl b)).leafSize = output := cut_leaves c (cuts c) _ _ _
  have hgate (g : cuts c) (v : Args c g.val → Bool) :
      (piece c (.inr ⟨g, v⟩)).leafSize = cost g := by
    apply Finset.sum_congr rfl
    intro a _
    exact cut_leaves c (cuts c) _ _ _
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp_rw [hout, hgate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_id]
  calc
    _ ≤ 4 * output + ∑ g : cuts c, 4 * cost g := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
        (Finset.sum_le_sum fun g _ => Nat.mul_le_mul_right _ (card_choices c g.val))
    _ = 4 * ((∑ g, cost g) + output) := by rw [← Finset.mul_sum, Nat.mul_add, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ hbranch

-- If every piece gives the same answer on two inputs, the guesses from the first
-- input still satisfy every gate equation on the second.
private theorem pieces_determine {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) (x y : BitString n)
    (h : ∀ i, (piece c i).eval interpretation x = (piece c i).eval interpretation y) :
    f x = f y := by
  let τ : cuts c → Bool := fun g => c.program.trace interpretation x (.gate g.val)
  have checks (g : cuts c) : (expand c (cuts c) τ g).eval interpretation y = τ g := by
    obtain ⟨v, he⟩ := expand_piece c τ g.val
    have agree := h (.inr ⟨g, v⟩)
    change (gatePiece c g.val v).eval interpretation x =
      (gatePiece c g.val v).eval interpretation y at agree
    rw [he, ← agree, ← he]
    change _ = c.program.trace interpretation x (.gate g.val)
    rw [c.program.trace_gate]
    exact congrArg (interpretation _) (funext fun _ => cut_eval_trueGuess c (cuts c) x _)
  obtain ⟨b, hb⟩ := cut_uniform c τ (c.outputs 0)
  have he := hb b (fun _ => rfl)
  have out := h (.inl b)
  calc
    f x = c.program.trace interpretation x (c.outputs 0) := (congrFun (hc x) 0).symm
    _ = (cut c (cuts c) τ (c.outputs 0)).eval interpretation x :=
      (cut_eval_trueGuess c (cuts c) x _).symm
    _ = (cut c (cuts c) τ (c.outputs 0)).eval interpretation y := by rw [he]; exact out
    _ = c.program.trace interpretation y (c.outputs 0) := cut_eval_of_checks c (cuts c) τ y checks _
    _ = f y := congrFun (hc y) 0

/-- A wiring-fixed family determines the output. It has at most two output cofactors and four
per cut gate, with at most four copies of the single-branch leaf budget in total. -/
public theorem exists_fixed_cofactors {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Formula signature n),
      Fintype.card ι ≤ 4 * ((reusedGates c).card + ∑ g ∈ reusedGates c, readCount c (.gate g)) + 2 ∧
      (∑ i, (F i).leafSize) ≤ 4 * (2 * c.size + 1) ∧
      ∀ x y, (∀ i, (F i).eval interpretation x = (F i).eval interpretation y) → f x = f y := by
  refine ⟨Index c, inferInstance, piece c, ?_, pieces_leaves c, pieces_determine c hc⟩
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool]
  have h := Finset.sum_le_sum (s := Finset.univ) fun g _ => card_choices c (g : cuts c).val
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id] at h
  have := card_cuts c
  omega

end PNP.ReuseMass
