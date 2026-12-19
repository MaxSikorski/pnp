/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth.Survival
import all PNP.ReuseDepth.Survival
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Splitting the rounds and counting free addresses

We use the private list criterion `free_through_list` of `PNP/ReuseDepth/Survival.lean`
through `import all`, and adapt
the counts in `PNP/ReuseDepth/Moments.lean` to the larger seeds. Each address still survives
with the same probability, and distinct addresses still survive independently in pairs.
-/

namespace PNP.ReuseDepthSharp

open Cslib Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString PNP.ReuseDepth
open scoped BigOperators

/-- We can split a list of seeds into two parts. The prefix fixes its entries first. -/
public theorem wide_append {m : ℕ} (hm : 32 < m) {r s : ℕ}
    (ks : Fin r → Fin (2 ^ 50) → BinaryField m) (ls : Fin s → Fin (2 ^ 50) → BinaryField m) :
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

variable {m : ℕ} (hm : 32 < m) (r : ℕ)

/-- Every weight contributes in proportion to the same survival probability. -/
public theorem wide_free_weight (w : Fin (2 ^ m) → ℕ) :
    (𝔼 ks : Fin r → Fin (2 ^ 50) → BinaryField m,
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
  rw [← Finset.expect_mul, expect_survival _ (by norm_num) _ r i]

/-- The expected square of the free count is at most the square of its mean plus its mean. -/
public theorem wide_free_square_le :
    (𝔼 ks : Fin r → Fin (2 ^ 50) → BinaryField m,
      ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0) ^ 2) ≤
      (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) ^ 2 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r := by
  let free (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :=
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free
  let X ks (i : Fin (2 ^ m)) : ℚ≥0 := if i ∈ free ks then 1 else 0
  let q := ((2 : ℚ≥0) ^ 32)⁻¹ ^ r
  have pair (i j : Fin (2 ^ m)) :
      (𝔼 ks, X ks i * X ks j) ≤ q ^ 2 + (if i = j then q else 0) := by
    by_cases h : i = j
    · subst j
      have diag (ks) : X ks i * X ks i = X ks i := by
        unfold X
        split <;> simp
      simp only [diag, ↓reduceIte]
      have mean : (𝔼 ks, X ks i) = q :=
        expect_survival (d := 2 ^ 50) (by omega) (by norm_num) ⟨32, hm⟩ r i
      rw [mean]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right h, add_zero]
    exact (expect_pair_survival (d := 2 ^ 50) (by omega) (by norm_num) ⟨32, hm⟩ r h).le
  have count (ks) : ((free ks).card : ℚ≥0) ^ 2 = ∑ i, ∑ j, X ks i * X ks j := by
    rw [sq, ← Finset.sum_mul_sum]
    simp [X]
  change (𝔼 ks, ((free ks).card : ℚ≥0) ^ 2) ≤ (2 ^ m * q) ^ 2 + 2 ^ m * q
  simp_rw [count, Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j).trans_eq ?_
  simp [Finset.sum_add_distrib, nsmul_eq_mul]
  ring

end PNP.ReuseDepthSharp
