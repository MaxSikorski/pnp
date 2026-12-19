/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
public import PNP.ReuseDepthSharp.Rounds
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Counting free bits with the larger seeds

As in `PNP/ReuseDepth.lean`, the second moment pays for excess free bits on bad prefixes.
For the description bound we show that four times the number of coefficients still fits
the same cutoff if we use at most one round per four units of arity.
-/

namespace PNP.ReuseDepthSharp

open Cslib Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators

variable {m : ℕ} (hm : 32 < m)

/-- For a free count `F` of mean `μ`, charge bad prefixes twice the mean and cover the
excess by `(F - μ) ^ 2 / μ`. This costs at most one extra bit on average. -/
public theorem wide_bad_free (r : ℕ) (bad : (Fin r → Fin (2 ^ 50) → BinaryField m) → Prop)
    [DecidablePred bad] :
    (𝔼 ks, if bad ks then
      ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0) else 0) ≤
      2 * (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) * (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) + 1 := by
  let F (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :=
    ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0)
  let μ := 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r
  have mean : (𝔼 ks, F ks) = μ :=
    Cslib.MCSP.expect_card_free_polynomialRestrictions_eq (d := 2 ^ 50)
      (by omega : m ≠ 0) (by norm_num) ⟨32, hm⟩ r
  have second : (𝔼 ks, F ks ^ 2) ≤ μ ^ 2 + μ := wide_free_square_le hm r
  -- Multiply through by μ and put the negative term on the left.
  have point (ks) : μ * (if bad ks then F ks else 0) + 2 * μ * F ks ≤
      2 * μ ^ 2 * (if bad ks then 1 else 0) + (F ks ^ 2 + μ ^ 2) := by
    by_cases h : bad ks
    · simp only [h, ite_true, mul_one]
      calc
        _ = 2 * (3 / 2 * μ) * F ks := by ring
        _ ≤ (3 / 2 * μ) ^ 2 + F ks ^ 2 := two_mul_le_add_sq _ _
        _ ≤ 3 * μ ^ 2 + F ks ^ 2 := by
          rw [mul_pow]
          gcongr
          rw [div_pow, div_le_iff₀ (by positivity)]
          norm_num
        _ = _ := by ring
    · simpa [h, add_comm] using two_mul_le_add_sq μ (F ks)
  have avg := Finset.expect_le_expect (s := Finset.univ) fun ks _ => point ks
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const, mean] at avg
  apply le_of_mul_le_mul_left _ (show 0 < μ by unfold μ; positivity)
  refine le_of_add_le_add_right (avg.trans ?_)
  exact (add_le_add le_rfl (add_le_add second le_rfl)).trans_eq (by dsimp [μ]; ring)

-- The coefficient term costs four times as much. The other terms cost the same.
private theorem wide_fit {r : ℕ} (hr : 4 * r ≤ m) (y : ℕ) :
    r * (2 * (m + 4 * y) + 134) ≤ m * (2 * (m + y) + 134) := by
  calc
    _ ≤ r * (4 * (2 * (m + y) + 134)) := Nat.mul_le_mul_left _ (by omega)
    _ = 4 * r * (2 * (m + y) + 134) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hr

/-- If `4 * r ≤ m`, filling the free bits with zero gives an accepted table.
Counting these bits costs at most the restricted formula size plus the description bound. -/
public theorem wide_free_le_description {r : ℕ} (hr : 4 * r ≤ m)
    (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card ≤
      formulaSize (PNP.MoreReuse.M m ∘
        (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill) +
      computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  refine card_free_le_formulaSize_add_description (polynomialRestrictionCutoff 16) m _
    (PartialAssignment.agrees_fill _ (fun _ => false)) ?_
  apply GapMCSP.slice_yesSet_eq_true_iff.mpr
  apply (Cslib.MCSP.complexity_polynomialRestrictions_fill_false_le
    (by omega) ⟨32, hm⟩ (List.ofFn ks)).trans
  simp only [List.length_ofFn, polynomialRestrictionCutoff]
  rw [show (2 : ℕ) ^ 50 = 4 * 2 ^ (3 * 16) by norm_num, mul_assoc 4 (2 ^ (3 * 16)),
    add_assoc _ (4 * 32), add_assoc _ (8 * 16)]
  exact Nat.add_le_add_left (wide_fit hr (2 ^ (3 * 16) * (13 * m ^ 2 + 8 * m))) 1

end PNP.ReuseDepthSharp
