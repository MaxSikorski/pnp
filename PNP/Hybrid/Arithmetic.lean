/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse

/-! # Finite arithmetic at arity `564 * u` -/

namespace PNP.ReuseMass.Hybrid

open Cslib.Circuits.Boolean Cslib.MCSP

private theorem hybrid_description_lt (u : ℕ) (hu : 1 ≤ u) :
    computableFunctionsLogBound (564 * u) (polynomialRestrictionCutoff 16 (564 * u)) <
      2 ^ 164 * u ^ 6 := by
  let m := 564 * u
  let s := polynomialRestrictionCutoff 16 m
  let X := 2 ^ 81 * u ^ 3
  have h2 : u ≤ u ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left u hu
  have h3 : u ^ 2 ≤ u ^ 3 := by
    simpa only [Nat.mul_one, pow_succ u 2] using Nat.mul_le_mul_left (u ^ 2) hu
  have hx : m + s + 3 ≤ X := by
    dsimp [m, s, X, polynomialRestrictionCutoff]
    nlinarith only [hu, h2, h3]
  calc
    _ ≤ (s + 1) * (2 * (m + s + 1) + 3) := computableFunctionsLogBound_le_poly m s
    _ ≤ X * (3 * X) := Nat.mul_le_mul (by omega) (by omega)
    _ = 3 * (2 ^ 162 * u ^ 6) := by dsimp [X]; ring
    _ < 4 * (2 ^ 162 * u ^ 6) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = _ := by ring

-- The light charge uses 32/128 of the survivors. The description and 16 use at most 1/128.
private theorem hybrid_charges_le (u h l : ℕ) (hu : 1 ≤ u) (hh : h ≤ 94 * u)
    (hl : l ≤ 2 ^ (86 * u - 7)) :
    32 * 2 ^ h * l + 16 + computableFunctionsLogBound (564 * u)
      (polynomialRestrictionCutoff 16 (564 * u)) ≤ 33 * 2 ^ (180 * u - 7) := by
  have hmass : 32 * 2 ^ h * l ≤ 32 * 2 ^ (180 * u - 7) := calc
    _ ≤ 32 * 2 ^ (94 * u) * 2 ^ (86 * u - 7) := by gcongr
    _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have hD := hybrid_description_lt u hu
  have hpoly : 2 ^ 164 * u ^ 6 ≤ 2 ^ (180 * u - 8) := calc
    _ ≤ 2 ^ 164 * (2 ^ u) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
    _ = 2 ^ (164 + u * 6) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h16 : 16 ≤ 2 ^ (180 * u - 8) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ 180 * u - 8)
  have hhalf : 2 ^ (180 * u - 7) = 2 ^ (180 * u - 8) * 2 := by
    rw [← pow_succ]; congr 1; omega
  omega

-- Check the first value exactly. The ratio improves with each additional unit of u.
private theorem ratio_le (u : ℕ) (hu : 138 ≤ u) :
    1024 * 19 ^ (12 * u) ≤ 95 * 2 ^ (51 * u) := by
  induction u, hu using Nat.le_induction with
  | base => decide +kernel
  | succ u _ ih =>
    rw [Nat.mul_succ 12, Nat.mul_succ 51, pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

/-- At the hybrid caps, the budget with twelve rounds per unit of `u` gives the circuit bound
with coefficient one. -/
public theorem pow_thirteen_of_hybrid_budget (u S h l : ℕ) (hu : 138 ≤ u)
    (hh : h ≤ 94 * u) (hl : l ≤ 2 ^ (86 * u - 7))
    (hb : 2 ^ (564 * u + 16 * (12 * u)) ≤ 4 * 2 ^ h * 19 ^ (12 * u) * (2 * S + 1) +
      (32 * 2 ^ h * l + 16 + computableFunctionsLogBound (564 * u)
        (polynomialRestrictionCutoff 16 (564 * u))) * 2 ^ (48 * (12 * u))) :
    (2 ^ (564 * u) : ℕ) ^ 13 ≤ S ^ 12 := by
  have hcost := Nat.mul_le_mul_right (2 ^ (48 * (12 * u)))
    (hybrid_charges_le u h l (by omega) hh hl)
  rw [mul_assoc 33, ← pow_add,
    show 180 * u - 7 + 48 * (12 * u) = 756 * u - 7 by omega] at hcost
  have htotal : 2 ^ (564 * u + 16 * (12 * u)) = 128 * 2 ^ (756 * u - 7) := by
    change _ = 2 ^ 7 * 2 ^ _
    rw [← pow_add]; congr 1; omega
  have hlead : 95 * 2 ^ (756 * u - 7) ≤ 4 * 2 ^ h * 19 ^ (12 * u) * (2 * S + 1) := by
    omega
  have hsize : 2 ^ (611 * u) ≤ S := by
    by_contra! hsmall
    apply (Nat.not_lt_of_le hlead)
    calc
      _ < 4 * 2 ^ h * 19 ^ (12 * u) * (2 * 2 ^ (611 * u)) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ ≤ 4 * 2 ^ (94 * u) * 19 ^ (12 * u) * (2 * 2 ^ (611 * u)) := by gcongr
      _ = 1024 * 19 ^ (12 * u) * 2 ^ (705 * u - 7) := by
        have he : 2 ^ (94 * u) * 2 ^ (611 * u) = 2 ^ 7 * 2 ^ (705 * u - 7) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [show (1024 : ℕ) = 8 * 2 ^ 7 by decide]
        linear_combination 8 * 19 ^ (12 * u) * he
      _ ≤ 95 * 2 ^ (51 * u) * 2 ^ (705 * u - 7) := Nat.mul_le_mul_right _ (ratio_le u hu)
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; omega
  calc
    _ = (2 ^ (611 * u) : ℕ) ^ 12 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left hsize 12

end PNP.ReuseMass.Hybrid
