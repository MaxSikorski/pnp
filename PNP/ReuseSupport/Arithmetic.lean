/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse

/-!
# The reuse support budget at arity `396 * u`

We bound the cost of describing a small circuit and compare both terms in the budget
with powers of two. The same estimates work for every `u ≥ 2`.
-/

namespace PNP.ReuseSupport

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP PNP.LimitedReuse
open scoped BigOperators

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

/-- If the gate count were below `2 ^ (429 * u)`, the two terms on the right would use
at most a quarter and an eighth of the left side, respectively. -/
public theorem pow_thirteen_of_schedule (u S : ℕ) (hu : 2 ≤ u)
    (h : 2 ^ (396 * u + 16 * (3 * u)) ≤
      2 * 19 ^ (3 * u) * (2 * S + 1) +
      2 * (8 + computableFunctionsLogBound (396 * u) (polynomialRestrictionCutoff 16 (396 * u))) *
        2 ^ (32 * (9 * u - 6) + 48 * (3 * u))) :
    (2 ^ (396 * u) : ℕ) ^ 13 ≤ S ^ 12 := by
  set D := computableFunctionsLogBound (396 * u) (polynomialRestrictionCutoff 16 (396 * u))
  by_contra hlt
  push Not at hlt
  have hS : S < 2 ^ (429 * u) := by
    by_contra hge
    push Not at hge
    apply absurd hlt
    push Not
    calc (2 ^ (396 * u) : ℕ) ^ 13 = (2 ^ (429 * u)) ^ 12 := by
          rw [← pow_mul, ← pow_mul]
          congr 1
          ring
      _ ≤ S ^ 12 := Nat.pow_le_pow_left hge 12
  have hT : 2 * S + 1 ≤ 2 * 2 ^ (429 * u) := by omega
  have h19 : 19 ^ (3 * u) ≤ 2 ^ (13 * u) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) u
  have first : 2 * 19 ^ (3 * u) * (2 * S + 1) ≤ 2 ^ (444 * u - 2) := calc
    _ ≤ 2 * 2 ^ (13 * u) * (2 * 2 ^ (429 * u)) := Nat.mul_le_mul (by omega) hT
    _ = 2 ^ (442 * u + 2) := by
      rw [show 442 * u + 2 = 1 + 13 * u + (1 + 429 * u) by ring, pow_add, pow_add, pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hD := description_lt u (by omega)
  have hu6 : u ^ 6 ≤ 2 ^ (6 * u) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6
  have h8 : 8 ≤ 2 ^ 160 * u ^ 6 := le_trans (by norm_num : 8 ≤ 2 ^ 160)
    (Nat.le_mul_of_pos_right _ (by positivity))
  have second : 2 * (8 + D) * 2 ^ (32 * (9 * u - 6) + 48 * (3 * u)) ≤ 2 ^ (444 * u - 3) := calc
    _ ≤ 4 * (2 ^ 160 * 2 ^ (6 * u)) * 2 ^ (432 * u - 192) := by
      rw [show 32 * (9 * u - 6) + 48 * (3 * u) = 432 * u - 192 by omega]
      apply Nat.mul_le_mul_right
      have := Nat.mul_le_mul_left (2 ^ 160) hu6
      omega
    _ = 2 ^ (438 * u - 30) := by
      rw [show 438 * u - 30 = 2 + 160 + 6 * u + (432 * u - 192) by omega, pow_add, pow_add,
        pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsplit : 2 ^ (444 * u) = 4 * 2 ^ (444 * u - 2) ∧
      2 ^ (444 * u - 2) = 2 * 2 ^ (444 * u - 3) := by
    constructor
    · rw [show 444 * u = 2 + (444 * u - 2) by omega, pow_add]
      norm_num
    · rw [show 444 * u - 2 = 1 + (444 * u - 3) by omega, pow_add]
      norm_num
  rw [show 396 * u + 16 * (3 * u) = 444 * u by ring] at h
  have hp : 0 < 2 ^ (444 * u - 3) := by positivity
  omega

end PNP.ReuseSupport
