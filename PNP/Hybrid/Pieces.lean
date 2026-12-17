/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse
import PNP.LimitedReuse.GuessCheck
import PNP.ReuseMass.Args
import PNP.Hybrid.Marks

/-!
# Cofactors after guessing the heavy gates

For each heavy guess, cut at the reused gates and the joins of two marked wires. Along
a wire outside the cut, the guess and one bit determine the cut formula. Record both
output choices, each conjoined with the heavy checks that see no marked arguments.
The first light gate needs just one formula. Every other active gate gets at most four.
-/

namespace PNP.ReuseMass.Hybrid

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse
open PNP.LimitedReuse.GuessCheck

variable {n : ℕ} (c : Circuit signature n 1) (H R : Finset (Fin c.size))

private def assign (σ : H → Bool) (b : Bool) (g : R) : Bool :=
  if hg : g.val ∈ H then σ ⟨g, hg⟩ else b

-- With the heavy values fixed, at most one marked argument needs to choose the bit
-- at a gate outside the cut. An unmarked wire works for either bit.
private theorem guessed_cut_uniform (P : Wire n c.size → Prop)
    (hcut : ∀ g : R, g.val ∉ H → P (.gate g.val))
    (hprop : ∀ g : Fin c.size, g ∉ R → ∀ a, P ((c.program.lines g).wires a) → P (.gate g))
    (hone : ∀ g : Fin c.size, g ∉ R → ∀ a b, P ((c.program.lines g).wires a) →
      P ((c.program.lines g).wires b) → a = b)
    (σ : H → Bool) (τ : R → Bool) (hτ : ∀ g : R, ∀ hg : g.val ∈ H, τ g = σ ⟨g, hg⟩)
    (w : Wire n c.size) :
    ∃ b : Bool, ∀ d : Bool, (P w → d = b) →
      cut c R τ w = cut c R (assign c H R σ d) w := by
  classical
  induction w using c.program.wire_induction with
  | input i => exact ⟨false, fun d _ => by simp only [cut.eq_1]⟩
  | gate g ih =>
    by_cases hg : g ∈ R
    · refine ⟨τ ⟨g, hg⟩, fun d hd => ?_⟩
      by_cases h : g ∈ H
      · simp [cut_gate, hg, assign, h, hτ ⟨g, hg⟩ h]
      · simp [cut_gate, hg, assign, h, hd (hcut ⟨g, hg⟩ h)]
    choose value hvalue using ih
    obtain ⟨b, hb⟩ : ∃ b, ∀ a, P ((c.program.lines g).wires a) → value a = b := by
      by_cases hm : ∃ a, P ((c.program.lines g).wires a)
      · obtain ⟨a, ha⟩ := hm
        exact ⟨value a, fun j hj => congrArg value (hone g hg j a hj ha)⟩
      · exact ⟨false, fun j hj => (hm ⟨j, hj⟩).elim⟩
    refine ⟨b, fun d hd => ?_⟩
    simp only [cut_gate, hg, ↓reduceDIte, expand]
    congr 1
    funext a
    exact hvalue a d fun ha => (hd (hprop g hg a ha)).trans (hb a ha).symm

variable (A : Finset R) (z : R)

private abbrev Index := Bool ⊕ Unit ⊕ (Σ g : A.erase z, Args c g.val.val → Bool)

private noncomputable def bundle (σ : H → Bool) (b : Bool) : Formula signature n :=
  let ν := assign c H R σ b
  (Formula.andList (Aᶜ.toList.map (checkGate c R ν))).and (cut c R ν (c.outputs 0))

private noncomputable def piece (σ : H → Bool) : Index c R A z → Formula signature n
  | .inl b => bundle c H R A σ b
  | .inr (.inl _) => expand c R (assign c H R σ false) z
  | .inr (.inr ⟨g, v⟩) => .gate (c.program.lines g.val.val).op fun a =>
      cut c R (assign c H R σ (v a)) ((c.program.lines g.val.val).wires a)

private theorem bundle_true (σ : H → Bool) (b : Bool) (x : BitString n) :
    (bundle c H R A σ b).eval interpretation x = true ↔
      (∀ g ∉ A, (expand c R (assign c H R σ b) g.val).eval interpretation x =
        assign c H R σ b g) ∧
      (cut c R (assign c H R σ b) (c.outputs 0)).eval interpretation x = true := by
  simp [bundle, List.all_eq_true, checkGate_true]

private theorem card_index (hz : z ∈ A) : Fintype.card (Index c R A z) ≤ 4 * A.card := by
  simp only [Index, Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool, Fintype.card_unit]
  have h := Finset.sum_le_sum (s := Finset.univ) fun g _ =>
    card_choices c (g : A.erase z).val.val
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_id] at h
  have := Finset.card_erase_add_one hz
  omega

-- Branch accounting counts every cut gate once. In our family an inactive check
-- appears twice, the first light gate once and each remaining gate at most four times.
private theorem pieces_leaves (hR : reusedGates c ⊆ R) (hz : z ∈ A) (σ : H → Bool) :
    (∑ i, (piece c H R A z σ i).leafSize) ≤ 4 * (2 * c.size + 1) := by
  let ν := assign c H R σ false
  let output := (cut c R ν (c.outputs 0)).leafSize
  let cost (g : R) := (expand c R ν g.val).leafSize
  have hbranch := branch_leaves c R ν (fun g hg => by
    have hr : g ∉ reusedGates c := fun h => hg (hR h)
    have h : readCount c (.gate g) < 2 := by simpa [reusedGates] using hr
    rw [reader_count]
    exact Nat.le_of_lt_succ h)
  simp only [branch, Formula.leafSize_and, Formula.leafSize_andList, List.map_map,
    Finset.sum_map_toList, Function.comp_apply, checkGate_leaves] at hbranch
  change (∑ g, cost g) + output ≤ 2 * c.size + 1 at hbranch
  have hout (b : Bool) : (piece c H R A z σ (.inl b)).leafSize =
      (∑ g ∈ Aᶜ, cost g) + output := by
    simp only [piece, bundle, Formula.leafSize_and, Formula.leafSize_andList, List.map_map,
      Finset.sum_map_toList, Function.comp_apply, checkGate_leaves]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun g _ => ?_) (cut_leaves c R _ _ _)
    exact Finset.sum_congr rfl fun a _ => cut_leaves c R _ _ _
  have hgate (g : A.erase z) (v : Args c g.val.val → Bool) :
      (piece c H R A z σ (.inr (.inr ⟨g, v⟩))).leafSize = cost g.val := by
    exact Finset.sum_congr rfl fun a _ => cut_leaves c R _ _ _
  have hfirst : (piece c H R A z σ (.inr (.inl default))).leafSize = cost z := rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_sigma]
  simp_rw [hout, hfirst, hgate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_id]
  have hrest := Finset.sum_le_sum (s := Finset.univ) fun g _ =>
    Nat.mul_le_mul_right (cost (g : A.erase z).val) (card_choices c g.val.val)
  rw [← Finset.mul_sum, Finset.sum_coe_sort] at hrest
  rw [← Finset.sum_add_sum_compl A cost, ← Finset.sum_erase_add A cost hz] at hbranch
  omega

-- Use the true guess for x. Agreement on the selected bundle makes its output
-- and all its checks true on y. The separate gate formulas transfer the other checks.
private theorem transfer {f : BooleanFunction n} (hc : c.Computes interpretation (single f))
    (P : Wire n c.size → Prop) (hinactive : ∀ g : R, g ∉ A → g.val ∈ H)
    (hunmarked : ∀ g : R, g ∉ A ∨ g = z → ∀ a, ¬ P ((c.program.lines g.val).wires a))
    (hcut : ∀ g : R, g.val ∉ H → P (.gate g.val))
    (hprop : ∀ g : Fin c.size, g ∉ R → ∀ a, P ((c.program.lines g).wires a) → P (.gate g))
    (hone : ∀ g : Fin c.size, g ∉ R → ∀ a b, P ((c.program.lines g).wires a) →
      P ((c.program.lines g).wires b) → a = b)
    (x y : BitString n)
    (h : ∀ σ i, (piece c H R A z σ i).eval interpretation x =
      (piece c H R A z σ i).eval interpretation y)
    (hx : f x = true) : f y = true := by
  let σ := fun g : H => c.program.trace interpretation x (.gate g.val)
  let τ := fun g : R => c.program.trace interpretation x (.gate g.val)
  have uniform := guessed_cut_uniform c H R P hcut hprop hone σ τ (fun _ _ => rfl)
  have fixed (g : R) (hg : g ∉ A ∨ g = z) (b : Bool) :
      expand c R τ g = expand c R (assign c H R σ b) g := by
    apply congrArg (Formula.gate _)
    funext a
    obtain ⟨_, hd⟩ := uniform ((c.program.lines g.val).wires a)
    exact hd b fun ha => (hunmarked g hg a ha).elim
  have truth (g : R) : (expand c R τ g).eval interpretation x = τ g := by
    change _ = c.program.trace interpretation x (.gate g.val)
    rw [c.program.trace_gate]
    exact congrArg (interpretation _) (funext fun _ => cut_eval_trueGuess c R x _)
  obtain ⟨b, hb⟩ := uniform (c.outputs 0)
  have out := hb b (fun _ => rfl)
  have heavy (g : R) (hg : g ∉ A) : assign c H R σ b g = τ g := by
    rw [assign, dite_eq_left (hinactive g hg)]
  have pass : (bundle c H R A σ b).eval interpretation x = true := by
    apply (bundle_true c H R A σ b x).mpr
    constructor
    · intro g hg
      rw [← fixed g (.inl hg) b, heavy g hg]
      exact truth g
    · rw [← out]
      exact (cut_eval_trueGuess c R x _).trans ((congrFun (hc x) 0).trans hx)
  obtain ⟨checks, result⟩ := (bundle_true c H R A σ b y).mp ((h σ (.inl b)).symm.trans pass)
  have allChecks (g : R) : (expand c R τ g).eval interpretation y = τ g := by
    by_cases hg : g ∈ A
    · refine Eq.trans ?_ (truth g)
      by_cases he : g = z
      · subst g
        rw [fixed z (.inr rfl) false]
        exact (h σ (.inr (.inl ()))).symm
      · let j : A.erase z := ⟨g, Finset.mem_erase.mpr ⟨he, hg⟩⟩
        choose v hv using fun a => uniform ((c.program.lines g.val).wires a)
        have eq : expand c R τ g = piece c H R A z σ (.inr (.inr ⟨j, v⟩)) :=
          congrArg (Formula.gate _) (funext fun a => hv a _ fun _ => rfl)
        rw [eq]
        exact (h σ _).symm
    · rw [fixed g (.inl hg) b, ← heavy g hg]
      exact checks g hg
  rw [← out, cut_eval_of_checks c R τ y allChecks] at result
  exact (congrFun (hc y) 0).symm.trans result

/-- One determining family for all guesses. When there are no light gates we use
a single formula for the function. Otherwise the saving at the first light gate
pays for the two output formulas in every guess. -/
public theorem exists_guessed_cofactors {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) (hH : H ⊆ reusedGates c) :
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → Formula signature n),
      Fintype.card ι ≤
        4 * 2 ^ H.card * (∑ g ∈ (reusedGates c \ H), (1 + readCount c (.gate g))) + 2 ∧
      (∑ i, (F i).leafSize) ≤ 4 * 2 ^ H.card * (2 * c.size + 1) ∧
      ∀ x y, (∀ i, (F i).eval interpretation x = (F i).eval interpretation y) → f x = f y := by
  classical
  by_cases hne : (reusedGates c \ H).Nonempty
  · obtain ⟨R, A, z, P, hR, hz, hcard, hi, hu, hc', hp, ho⟩ := exists_marks c H hne
    refine ⟨(H → Bool) × Index c R A z, inferInstance,
      fun i => piece c H R A z i.1 i.2, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      apply Nat.le_add_right_of_le
      rw [mul_comm 4, mul_assoc]
      exact Nat.mul_le_mul_left _ ((card_index c R A z hz).trans (Nat.mul_le_mul_left 4 hcard))
    · rw [Fintype.sum_prod_type]
      refine (Finset.sum_le_sum fun σ _ => pieces_leaves c H R A z hR hz σ).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_coe, nsmul_eq_mul, Nat.cast_id]
      ring
    · intro x y h
      have step := transfer c H R A z hc P hi hu hc' hp ho
      exact Bool.eq_iff_iff.mpr ⟨step x y (fun σ i => h (σ, i)),
        step y x (fun σ i => (h (σ, i)).symm)⟩
  · have heq := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)) hH
    obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
    refine ⟨Unit, inferInstance, fun _ => F, ?_, ?_, ?_⟩
    · rw [Fintype.card_unit]
      omega
    · have h := formulaSize_le_of_reusedGates hc
      rw [heq] at h
      rw [Fintype.sum_unique, hsize, mul_assoc]
      exact h.trans (Nat.le_mul_of_pos_left _ (by decide))
    · intro x y h
      exact (hF x).symm.trans ((h ()).trans (hF y))

end PNP.ReuseMass.Hybrid
