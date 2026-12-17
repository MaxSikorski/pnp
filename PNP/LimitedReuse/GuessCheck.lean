/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Program
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Guessing the values of shared gates

For a fixed guess, cutting the wires of the chosen gates gives one output formula and
one consistency check per chosen gate. Counting leaves at every read lets us cancel
the leaves of gates expanded at their unique reader.
-/

namespace PNP.LimitedReuse.GuessCheck

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {n : ℕ} (c : Circuit signature n 1) (R : Finset (Fin c.size)) (τ : R → Bool)

@[expose] public def rank {s : ℕ} : Wire n s → ℕ :=
  Wire.elim (fun _ => 0) (fun g => g.val + 1)

@[expose] public def cut : (w : Wire n c.size) → Formula signature n
  | .input i => .input i
  | .gate g =>
    if h : g ∈ R then .const (τ ⟨g, h⟩)
    else .gate (c.program.lines g).op fun a => cut ((c.program.lines g).wires a)
termination_by w => rank w
decreasing_by
  cases e : (c.program.lines g).wires a with
  | input i => exact Nat.zero_lt_succ _
  | gate j => exact Nat.succ_lt_succ (c.program.lt_of_lines_wires_eq_gate g a j e)

-- Expand the operation even at a chosen gate, where its readers see only the guess.
@[expose] public def expand (g : Fin c.size) : Formula signature n :=
  .gate (c.program.lines g).op fun a => cut c R τ ((c.program.lines g).wires a)

public theorem cut_gate (g : Fin c.size) :
    cut c R τ (.gate g) = if h : g ∈ R then .const (τ ⟨g, h⟩) else expand c R τ g := by
  rw [cut]
  rfl

public def checkGate (g : R) : Formula signature n :=
  if τ g then expand c R τ g else (expand c R τ g).not

public theorem checkGate_true (x : BitString n) (g : R) :
    (checkGate c R τ g).eval interpretation x = true ↔
      (expand c R τ g).eval interpretation x = τ g := by
  cases h : τ g <;> simp [checkGate, h]

public theorem checkGate_leaves (g : R) :
    (checkGate c R τ g).leafSize = (expand c R τ g).leafSize := by
  cases h : τ g <;> simp [checkGate, h]

@[expose] public noncomputable def branch : Formula signature n :=
  (Formula.andList (Finset.univ.toList.map (checkGate c R τ))).and (cut c R τ (c.outputs 0))

private theorem branch_true (x : BitString n) :
    (branch c R τ).eval interpretation x = true ↔
      (∀ g : R, (expand c R τ g).eval interpretation x = τ g) ∧
      (cut c R τ (c.outputs 0)).eval interpretation x = true := by
  simp [branch, List.all_eq_true, checkGate_true]

-- Passing every check makes the values of the cut formulas satisfy every gate equation.
public theorem cut_eval_of_checks (x : BitString n)
    (h : ∀ g : R, (expand c R τ g).eval interpretation x = τ g) (w : Wire n c.size) :
    (cut c R τ w).eval interpretation x = c.program.trace interpretation x w := by
  apply congrFun (Program.eq_trace_of_forall_gate
    (v := fun u => (cut c R τ u).eval interpretation x)
    (fun i => by rw [cut]; rfl) (fun g => ?_)) w
  rw [cut_gate]
  split
  · next hg => exact (h ⟨g, hg⟩).symm
  · rfl

public theorem cut_eval_trueGuess (x : BitString n) (w : Wire n c.size) :
    (cut c R (fun g => c.program.trace interpretation x (.gate g)) w).eval interpretation x =
      c.program.trace interpretation x w := by
  induction w using c.program.wire_induction with
  | input i => rw [cut]; rfl
  | gate g ih =>
    rw [cut_gate]
    split
    · rfl
    · rw [c.program.trace_gate]
      exact congrArg (interpretation _) (funext ih)

-- Every read is an argument slot or the single circuit output.
public abbrev Reader := (Σ g : Fin c.size, Fin (signature.Arity (c.program.lines g).op)) ⊕ Fin 1

@[expose] public def source : Reader c → Wire n c.size
  | .inl ⟨g, a⟩ => (c.program.lines g).wires a
  | .inr o => c.outputs o

private theorem card_reader : Fintype.card (Reader c) ≤ 2 * c.size + 1 := by
  unfold Reader
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun g _ => Program.fanInAtMost_iff.mp c.program.fanInAtMost_two g)
  simpa [Nat.mul_comm] using Nat.add_le_add_right h 1

-- Sum by the reader first, then by the gate that supplied it. Each input read
-- contributes at most one, even when several readers select the same input.
private theorem sum_source_le (weight : Wire n c.size → ℕ) (hi : ∀ i, weight (.input i) = 1)
    (hg : ∀ g, (∑ r : Reader c, if source c r = .gate g then 1 else 0) * weight (.gate g)
      ≤ weight (.gate g)) :
    (∑ r, weight (source c r)) ≤ Fintype.card (Reader c) + ∑ g, weight (.gate g) := by
  have atWire (w : Wire n c.size) :
      weight w ≤ 1 + ∑ g, if w = .gate g then weight (.gate g) else 0 := by
    cases w <;> simp [hi]
  calc
    (∑ r, weight (source c r)) ≤
        ∑ r, (1 + ∑ g, if source c r = .gate g then weight (.gate g) else 0) :=
      Finset.sum_le_sum fun r _ => atWire (source c r)
    _ = Fintype.card (Reader c) +
        ∑ g, (∑ r : Reader c, if source c r = .gate g then 1 else 0) * weight (.gate g) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun r g =>
        if source c r = .gate g then weight (.gate g) else 0)]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro g _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        split <;> simp
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum fun g _ => hg g) _

public theorem branch_leaves
    (one : ∀ g ∉ R, (∑ r : Reader c, if source c r = .gate g then 1 else 0) ≤ 1) :
    (branch c R τ).leafSize ≤ 2 * c.size + 1 := by
  let weight := fun w => (cut c R τ w).leafSize
  let leaves := fun g => (expand c R τ g).leafSize
  have total := sum_source_le c weight (fun i => by simp [weight, cut]) (fun g => by
    by_cases hg : g ∈ R
    · simp [weight, cut_gate, hg]
    · simpa only [one_mul] using Nat.mul_le_mul_right (weight (.gate g)) (one g hg))
  -- The checks supply the expansion at each chosen gate. All other expansions
  -- are already present in the sum of cut gate weights and cancel from both sides.
  have chosen : (∑ g : R, leaves g) = ∑ g, if g ∈ R then leaves g else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact (Finset.sum_subtype R (fun _ => Iff.rfl) leaves).symm
  have partition : (∑ g : R, leaves g) + (∑ g, weight (.gate g)) = ∑ g, leaves g := by
    rw [chosen, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h : g ∈ R <;> simp [weight, cut_gate, h, leaves]
  have balance : (branch c R τ).leafSize + (∑ g, weight (.gate g)) =
      ∑ r, weight (source c r) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one]
    simp only [branch, Formula.leafSize_and, Formula.leafSize_andList, List.map_map,
      Finset.sum_map_toList, Function.comp_apply, checkGate_leaves]
    change (∑ g : R, leaves g) + weight (c.outputs 0) + (∑ g, weight (.gate g)) =
      (∑ g, leaves g) + weight (c.outputs 0)
    rw [Nat.add_right_comm, partition]
  exact (Nat.le_of_add_le_add_right (balance.trans_le total)).trans (card_reader c)

/-- Guess the values in `R`, check their defining operations, and disjoin all passing branches.
A gate outside `R` may occur in at most one argument slot or output. -/
public theorem bound {f : BooleanFunction n} (hc : c.Computes interpretation (single f))
    (one : ∀ g ∉ R, (∑ k : Fin c.size, ∑ a,
      if (c.program.lines k).wires a = .gate g then 1 else 0) +
        (if c.outputs 0 = .gate g then 1 else 0) ≤ 1) :
    formulaSize f ≤ 2 ^ R.card * (2 * c.size + 1) := by
  classical
  let F := Formula.orList (Finset.univ.toList.map (branch c R))
  have computes : F.Computes interpretation f := by
    intro x
    have output : c.program.trace interpretation x (c.outputs 0) = f x := congrFun (hc x) 0
    rw [Bool.eq_iff_iff, ← output]
    have accepts : F.eval interpretation x = true ↔
        ∃ τ, (branch c R τ).eval interpretation x = true := by
      simp [F, List.any_eq_true]
    rw [accepts]
    constructor
    · rintro ⟨τ, hτ⟩
      obtain ⟨checks, out⟩ := (branch_true c R τ x).mp hτ
      rwa [cut_eval_of_checks c R τ x checks] at out
    · intro out
      let truth := fun g : R => c.program.trace interpretation x (.gate g)
      refine ⟨truth, (branch_true c R truth x).mpr ⟨fun g => ?_, ?_⟩⟩
      · change _ = c.program.trace interpretation x (.gate g.val)
        rw [c.program.trace_gate]
        exact congrArg (interpretation _) (funext fun _ => cut_eval_trueGuess c R x _)
      · exact (cut_eval_trueGuess c R x _).trans out
  have reads (g : Fin c.size) (hg : g ∉ R) :
      (∑ r : Reader c, if source c r = .gate g then 1 else 0) ≤ 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_one]
    exact one g hg
  calc
    formulaSize f ≤ F.leafSize := formulaSize_le computes
    _ = ∑ τ, (branch c R τ).leafSize := by
      simp [F, List.map_map, Finset.sum_map_toList]
    _ ≤ ∑ _ : R → Bool, (2 * c.size + 1) := Finset.sum_le_sum fun τ _ => branch_leaves c R τ reads
    _ = _ := by simp

end PNP.LimitedReuse.GuessCheck
