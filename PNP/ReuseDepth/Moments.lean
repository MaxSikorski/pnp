/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth.Survival
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Weighted mean and second moment of the free count

We count surviving addresses with their multiplicities. To bound the second moment we
count ordered pairs, allowing one extra copy of the mean for the diagonal.
-/

namespace PNP.ReuseDepth

open Cslib Cslib.Circuits.Boolean Cslib.MCSP
open scoped BigOperators

variable {m : ℕ} (hm : 32 < m) (r : ℕ)

/-- Every weight contributes in proportion to the same survival probability. -/
public theorem expect_free_weight (w : Fin (2 ^ m) → ℕ) :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m,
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
  rw [← Finset.expect_mul, expect_survival _ (by decide) _ r i]

/-- The expected square of the free count is at most the square of its mean plus its mean. -/
public theorem expect_free_square_le :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m,
      ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0) ^ 2) ≤
      (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) ^ 2 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r := by
  let free (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :=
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
        expect_survival (d := 2 ^ 48) (by omega) (by decide) ⟨32, hm⟩ r i
      rw [mean]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right h, add_zero]
    exact (expect_pair_survival (d := 2 ^ 48) (by omega) (by decide) ⟨32, hm⟩ r h).le
  have count (ks) : ((free ks).card : ℚ≥0) ^ 2 = ∑ i, ∑ j, X ks i * X ks j := by
    rw [sq, ← Finset.sum_mul_sum]
    simp [X]
  change (𝔼 ks, ((free ks).card : ℚ≥0) ^ 2) ≤ (2 ^ m * q) ^ 2 + 2 ^ m * q
  simp_rw [count, Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j).trans_eq ?_
  simp [Finset.sum_add_distrib, nsmul_eq_mul]
  ring

end PNP.ReuseDepth
