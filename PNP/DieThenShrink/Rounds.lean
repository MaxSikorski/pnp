/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import CslibFrontier.Computability.Circuit.Support
public import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
import PNP.ReuseDepth.Survival

/-!
# Splitting the rounds and counting free positions

We split a list of restrictions at any round. To find the mean of a weighted count, we
sum the contribution of each position over the seeds for which it stays free.
-/

namespace PNP.DieThenShrink

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString PNP.LimitedReuse
open scoped BigOperators

variable {m d : ℕ}

-- The all-zero and all-one completions disagree exactly at the free addresses.
private theorem free_through_list (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (i : Fin (2 ^ m)) :
    polynomialRestrictions hm b cs i = none ↔ ∀ c ∈ cs, polynomialRestriction hm c b i = none := by
  have free (ρ : PartialAssignment (Fin (2 ^ m))) :
      ρ i = none ↔ ρ.fill (fun _ => false) i ≠ ρ.fill (fun _ => true) i := by
    cases e : ρ i <;> simp [PartialAssignment.fill, e]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [free, List.forall_mem_cons]
    simp only [← ih]
    simp only [fill_polynomialRestrictions, List.foldr_cons]
    simp only [← fill_polynomialRestrictions]
    cases e : polynomialRestriction hm c b i <;> simp [e, ← free]

/-- We can split a list of seeds into two parts. The prefix fixes its entries first. -/
public theorem restrictions_append_any (hm : 32 < m) {r s : ℕ}
    (ks : Fin r → Fin d → BinaryField m) (ls : Fin s → Fin d → BinaryField m) :
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn (Fin.append ks ls))).fill =
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill ∘
        (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ls)).fill ∧
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn (Fin.append ks ls))).free =
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free ∩
        (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ls)).free := by
  rw [List.ofFn_fin_append]
  constructor
  · funext x
    simp only [Function.comp_apply, fill_polynomialRestrictions, List.foldr_append]
  · ext i
    simp only [Finset.mem_inter, PartialAssignment.mem_free, free_through_list,
      List.mem_append, or_imp, forall_and]

/-- Every weight contributes in proportion to the same survival probability. -/
public theorem expect_free_weight_any (hm : 32 < m) (hd : 1 ≤ d) (r : ℕ)
    (w : Fin (2 ^ m) → ℕ) :
    (𝔼 ks : Fin r → Fin d → BinaryField m,
      ((∑ i ∈ (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free, w i : ℕ) :
        ℚ≥0)) = ((2 : ℚ≥0) ^ 32)⁻¹ ^ r * (∑ i, w i : ℕ) := by
  have weighted (s : Finset (Fin (2 ^ m))) :
      ((∑ i ∈ s, w i : ℕ) : ℚ≥0) =
        ∑ i, (if i ∈ s then (1 : ℚ≥0) else 0) * w i := by
    simp [ite_mul]
  conv_lhs => simp only [weighted]
  rw [Finset.expect_sum_comm, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.expect_mul, PNP.ReuseDepth.expect_survival (by omega) hd ⟨32, hm⟩ r i]

end PNP.DieThenShrink
