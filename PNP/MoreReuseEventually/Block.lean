/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import PNP.MoreReuseEventually.Arithmetic

/-!
# Formula and circuit size in a block of 129 arities

After `4 t` restriction rounds we keep the full exponent `m - 128 t`, including the remainder
of `m` on division by 129. We then use guess and check to turn the formula bound into a bound
on the number of gates.
-/

namespace PNP.MoreReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.LimitedReuse

private def D (m : ℕ) := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)

/-- In block `t ≥ 102`, twice the formula size is at least `2 ^ (m + 47 t)`. -/
public theorem formulaSize_lower_of_block {m t : ℕ} (ht : 102 ≤ t) (lo : 129 * t ≤ m)
    (hi : m < 129 * (t + 1)) : 2 ^ (m + 47 * t) ≤ 2 * formulaSize (M m) := by
  let q := m - 128 * t
  let L := formulaSize (M m)
  have hcut := formulaSize_slice_lower_bound (polynomialRestrictionCutoff 16) (m := m) (k := 16)
    (by norm_num) (by omega) (4 * t) (by dsimp [polynomialRestrictionCutoff]; gcongr; omega)
  change (2 : ℚ≥0) ^ m * ((2 ^ 32)⁻¹) ^ (4 * t) ≤
    (19 / 2 ^ 48) ^ (4 * t) * L + D m + 8 at hcut
  conv_lhs at hcut =>
    rw [inv_pow, ← pow_mul, show m = q + 32 * (4 * t) by omega,
      pow_add, mul_inv_cancel_right₀ (by positivity)]
  -- The saving from 19 ^ 4 < 2 ^ 17 gives a factor of at most two thirds from block 102.
  have hshrink : (19 / (2 : ℚ≥0) ^ 48) ^ (4 * t) ≤ 2 / 3 * (2 ^ (175 * t))⁻¹ := by
    have h4 : (19 / (2 : ℚ≥0) ^ 48) ^ 4 = (19 ^ 4 / 2 ^ 17) * (2 ^ 175)⁻¹ := by norm_num
    rw [pow_mul, h4, mul_pow, pow_mul, inv_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h102 : (19 ^ 4 / 2 ^ 17 : ℚ≥0) ^ 102 ≤ 2 / 3 := by
      rw [div_pow]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      exact_mod_cast (show (19 ^ 4 : ℕ) ^ 102 * 3 ≤ 2 * (2 ^ 17) ^ 102 by norm_num)
    exact (pow_le_pow_of_le_one (by positivity)
      (by rw [div_le_iff₀ (by positivity)]; norm_num) ht).trans h102
  have hD : (D m : ℚ≥0) + 8 ≤ 2 ^ q * 2 / 3 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℚ≥0) < 3)).2
    rw [mul_comm, ← pow_succ]
    exact_mod_cast (description_le_two_pow_block ht hi).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega : t + 1 ≤ q + 1))
  have hthird : (2 : ℚ≥0) ^ q / 3 ≤ 2 / 3 * (2 ^ (175 * t))⁻¹ * L := by
    apply (add_le_add_iff_right ((2 : ℚ≥0) ^ q * 2 / 3)).mp
    calc
      _ = (2 : ℚ≥0) ^ q := by ring
      _ ≤ (19 / 2 ^ 48) ^ (4 * t) * L + (D m + 8) := by simpa only [add_assoc] using hcut
      _ ≤ _ := by gcongr
  have hfinal : (2 : ℚ≥0) ^ (m + 47 * t) ≤ 2 * L := calc
    _ = (2 ^ q / 3) * 2 ^ (175 * t) * 3 := by
      rw [show m + 47 * t = q + 175 * t by omega, pow_add]
      ring
    _ ≤ (2 / 3 * ((2 : ℚ≥0) ^ (175 * t))⁻¹ * L) * 2 ^ (175 * t) * 3 := by gcongr
    _ = 2 * (L : ℚ≥0) := by field_simp
  exact_mod_cast hfinal

/-- If `2 ^ B ≤ 2 L` for the formula size `L`, a circuit deciding the slice with `S` gates, `b`
reused, has `2 ^ e ≤ S` whenever `b + e + 2 ≤ B`: guess and check costs one bit per reused gate,
one for the factor two in `2 L` and one for passing from `S` gates to `2 S + 1` leaves. -/
public theorem size_lower_of_formulaSize {m B e : ℕ} {c : Circuit signature (2 ^ m) 1}
    (hc : c.Computes interpretation (single (M m))) (hL : 2 ^ B ≤ 2 * formulaSize (M m))
    (he : (reusedGates c).card + e + 2 ≤ B) : 2 ^ e ≤ c.size := by
  by_contra! hs
  have hsmall : 2 * c.size + 1 < 2 ^ (e + 1) := by rw [pow_succ]; omega
  apply not_lt_of_ge hL
  calc
    _ ≤ 2 * (2 ^ (reusedGates c).card * (2 * c.size + 1)) :=
      Nat.mul_le_mul_left 2 (formulaSize_le_of_reusedGates hc)
    _ < 2 * (2 ^ (reusedGates c).card * 2 ^ (e + 1)) := by gcongr
    _ = 2 ^ ((reusedGates c).card + e + 2) := by
      rw [← pow_add, mul_comm, ← pow_succ]
      congr 1
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) he

end PNP.MoreReuse
