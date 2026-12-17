/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse

/-! # Finite arithmetic at arity `396 * u` -/

namespace PNP.ReuseMass

open Cslib.Circuits.Boolean Cslib.MCSP

private theorem description_lt (u : ℕ) (hu : 1 ≤ u) :
    computableFunctionsLogBound (396 * u) (polynomialRestrictionCutoff 16 (396 * u)) <
      2 ^ 160 * u ^ 6 := by
  let m := 396 * u
  let s := polynomialRestrictionCutoff 16 m
  let X := 2 ^ 79 * u ^ 3
  have h2 : u ≤ u ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left u hu
  have h3 : u ^ 2 ≤ u ^ 3 := by
    simpa only [Nat.mul_one, pow_succ u 2] using Nat.mul_le_mul_left (u ^ 2) hu
  have hx : m + s + 3 ≤ X := by
    dsimp [m, s, X, polynomialRestrictionCutoff]
    nlinarith only [hu, h2, h3]
  calc
    _ ≤ (s + 1) * (2 * (m + s + 1) + 3) := computableFunctionsLogBound_le_poly m s
    _ ≤ X * (3 * X) := Nat.mul_le_mul (by omega) (by omega)
    _ = 3 * (2 ^ 158 * u ^ 6) := by dsimp [X]; ring
    _ < 4 * (2 ^ 158 * u ^ 6) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring

private theorem charges_le (u mass : ℕ) (hu : 2 ≤ u) (hb : mass ≤ 2 ^ (300 * u - 7)) :
    32 * mass + 16 + computableFunctionsLogBound (396 * u)
      (polynomialRestrictionCutoff 16 (396 * u)) ≤ 2 ^ (300 * u - 1) := by
  have hmass : 32 * mass ≤ 2 ^ (300 * u - 2) := calc
    _ ≤ 2 ^ 5 * 2 ^ (300 * u - 7) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hD := description_lt u (by omega)
  have hpoly : 2 ^ 160 * u ^ 6 ≤ 2 ^ (300 * u - 3) := calc
    _ ≤ 2 ^ 160 * (2 ^ u) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
    _ = 2 ^ (160 + u * 6) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h16 : 16 ≤ 2 ^ (300 * u - 3) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 300 * u - 3)
  have hquarter : 2 ^ (300 * u - 2) = 2 ^ (300 * u - 3) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hhalf : 2 ^ (300 * u - 1) = 2 ^ (300 * u - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  omega

/-- Convert the additive shrinkage inequality for three rounds per unit of `u` into the
coefficient-one circuit bound. The description estimate holds uniformly down to `u = 2`. -/
public theorem pow_thirteen_of_shrinkage (u S mass : ℕ) (hu : 2 ≤ u)
    (hb : mass ≤ 2 ^ (300 * u - 7))
    (h : (2 : ℚ≥0) ^ (396 * u) * ((2 ^ 32)⁻¹) ^ (3 * u) ≤
      4 * (19 / 2 ^ 48) ^ (3 * u) * (2 * S + 1) + 32 * mass + 16 +
        computableFunctionsLogBound (396 * u) (polynomialRestrictionCutoff 16 (396 * u))) :
    (2 ^ (396 * u) : ℕ) ^ 13 ≤ S ^ 12 := by
  let D := computableFunctionsLogBound (396 * u) (polynomialRestrictionCutoff 16 (396 * u))
  let L : ℚ≥0 := 2 * S + 1
  change _ ≤ 4 * _ * L + 32 * mass + 16 + D at h
  rw [inv_pow, ← pow_mul, show 396 * u = 300 * u + 32 * (3 * u) by omega, pow_add,
    mul_inv_cancel_right₀ (by positivity)] at h
  have ha : (19 / (2 : ℚ≥0) ^ 48) ^ (3 * u) ≤ (2 ^ (131 * u))⁻¹ := by
    rw [pow_mul, pow_mul, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_pow, inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num
  have hcost : (32 : ℚ≥0) * mass + 16 + D ≤ 2 ^ (300 * u - 1) := by
    exact_mod_cast charges_le u mass hu hb
  have half : (2 : ℚ≥0) ^ (300 * u - 1) ≤ 4 * (2 ^ (131 * u))⁻¹ * L := by
    apply (add_le_add_iff_right ((2 : ℚ≥0) ^ (300 * u - 1))).mp
    calc
      _ = (2 : ℚ≥0) ^ (300 * u) := by
        rw [← mul_two, ← pow_succ]; congr 1; omega
      _ ≤ 4 * (19 / 2 ^ 48) ^ (3 * u) * L + (32 * mass + 16 + D) := by
        simpa only [add_assoc] using h
      _ ≤ _ := add_le_add (by gcongr) hcost
  have cleared : (2 : ℚ≥0) ^ (431 * u - 1) ≤ 4 * L := calc
    _ = 2 ^ (300 * u - 1) * 2 ^ (131 * u) := by rw [← pow_add]; congr 1; omega
    _ ≤ (4 * (2 ^ (131 * u))⁻¹ * L) * 2 ^ (131 * u) :=
      mul_le_mul_of_nonneg_right half (by positivity)
    _ = _ := by field_simp
  have hnat : 2 ^ (431 * u - 1) ≤ 4 * (2 * S + 1) := by
    dsimp only [L] at cleared
    exact_mod_cast cleared
  have hfour : 2 ^ (431 * u - 1) = 2 ^ (431 * u - 3) * 4 := by
    change _ = 2 ^ (431 * u - 3) * 2 ^ 2
    rw [← pow_add]; congr 1; omega
  have htwo : 2 ^ (431 * u - 3) = 2 ^ (431 * u - 4) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have hS : 2 ^ (431 * u - 4) ≤ S := by omega
  have htarget : 2 ^ (429 * u) ≤ S :=
    (Nat.pow_le_pow_right (by decide) (by omega : 429 * u ≤ 431 * u - 4)).trans hS
  calc
    _ = (2 ^ (429 * u) : ℕ) ^ 12 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left htarget 12

end PNP.ReuseMass
