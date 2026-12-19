/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.MCSP.FormulaLowerBound

/-!
# The budget at arity `4800 * u`

Below `2 ^ (5200 * u)` gates the four terms cover at most an eighth, an eighth, a quarter
and an eighth of the left side. We adapt the estimates of `PNP/ReuseDepth/Arithmetic.lean`.
We bound the logarithm first, then prove the description estimate by induction from four.
-/

namespace PNP.ReuseDepthSharp

open Cslib.Circuits.Boolean Cslib.MCSP

private theorem wide_growth (f : ℕ → ℕ) {u : ℕ} (hu : 4 ≤ u) (base : f 4 ≤ 2 ^ (32 * 4))
    (step : ∀ v, 4 ≤ v → f (v + 1) ≤ f v * 2 ^ 32) : f u ≤ 2 ^ (32 * u) := by
  induction u, hu using Nat.le_induction with
  | base => exact base
  | succ v hv ih =>
    rw [Nat.mul_succ, pow_add]
    exact (step v hv).trans (Nat.mul_le_mul_right _ ih)

private theorem wide_count_le {u : ℕ} (hu : 4 ≤ u) :
    64 * (4800 * u) ^ 2 ≤ 2 ^ (32 * u) := by
  apply wide_growth (fun v => 64 * (4800 * v) ^ 2) hu (by decide)
  intro v hv
  calc
    _ ≤ 64 * (4800 * (v * 2)) ^ 2 := by gcongr; omega
    _ = 64 * (4800 * v) ^ 2 * 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

-- At u = 1 this coefficient is exactly one more than the cutoff.
private abbrev wide_coefficient : ℕ := polynomialRestrictionCutoff 16 4800 + 1

private theorem wide_description_growth {u : ℕ} (hu : 4 ≤ u) :
    8 * (9 + wide_coefficient * u ^ 3 * (183 + 6 * u)) ≤ 2 ^ (32 * u) := by
  apply wide_growth (fun v => 8 * (9 + wide_coefficient * v ^ 3 * (183 + 6 * v))) hu (by decide)
  intro v hv
  calc
    _ ≤ 8 * (9 * 16 + wide_coefficient * (v * 2) ^ 3 * ((183 + 6 * v) * 2)) := by
      gcongr <;> omega
    _ = 8 * (9 + wide_coefficient * v ^ 3 * (183 + 6 * v)) * 16 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

private theorem wide_description_le {u : ℕ} (hu : 4 ≤ u) :
    8 * (9 + computableFunctionsLogBound (4800 * u)
      (polynomialRestrictionCutoff 16 (4800 * u))) ≤ 2 ^ (32 * u) := by
  have h1 : 1 ≤ u := by omega
  let m := 4800 * u
  let s := polynomialRestrictionCutoff 16 m
  have h2 : u ≤ u ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left u h1
  have h3 : u ^ 2 ≤ u ^ 3 := by
    simpa only [Nat.mul_one, pow_succ u 2] using Nat.mul_le_mul_left (u ^ 2) h1
  have hs : s + 1 ≤ wide_coefficient * u ^ 3 := by
    dsimp [m, s, wide_coefficient, polynomialRestrictionCutoff]
    nlinarith only [hu, h2, h3]
  have hx : m + s + 1 ≤ 2 ^ (90 + 3 * u) := calc
    _ ≤ 2 ^ 90 * u ^ 3 := by
      dsimp [wide_coefficient, polynomialRestrictionCutoff] at hs
      dsimp [m]
      omega
    _ ≤ 2 ^ 90 * (2 ^ u) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = _ := by rw [pow_add, mul_comm 3 u, pow_mul]
  have hlog : Nat.clog 2 (m + s + 1) ≤ 90 + 3 * u := (Nat.clog_le_iff_le_pow (by decide)).2 hx
  have hc : 2 * Nat.clog 2 (m + s + 1) + 3 ≤ 183 + 6 * u := by omega
  refine le_trans ?_ (wide_description_growth hu)
  exact Nat.mul_le_mul_left 8 (Nat.add_le_add_left (Nat.mul_le_mul hs hc) 9)

private theorem wide_output_le {u S : ℕ} (hu : 4 ≤ u) (hS : 2 * S + 1 ≤ 2 * 2 ^ (5200 * u)) :
    8 * (8 ^ (32 * u) * 2 ^ (32 * (32 * u + u) + 48 * (117 * u - u)) * (2 * S + 1)) ≤
      2 ^ (11936 * u) := by
  refine (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hS)).trans ?_
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_add, ← pow_succ', ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem wide_prefix_le {u S : ℕ} (hu : 4 ≤ u) (hS : 2 * S + 1 ≤ 2 * 2 ^ (5200 * u)) :
    8 * (2 * 2 ^ (4800 * u) * 8 ^ (117 * u - u) * 2 ^ (48 * (32 * u)) * (2 * S + 1)) ≤
      2 ^ (11936 * u) := by
  refine (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hS)).trans ?_
  rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add,
    ← pow_succ', ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem wide_reused_le {u b : ℕ} (hu : 4 ≤ u) (hb : b ≤ (4800 * u) ^ 2) :
    4 * (16 * 2 ^ (4800 * u) * 2 ^ (48 * (32 * u + (117 * u - u))) * b) ≤
      2 ^ (11936 * u) := by
  let e := 48 * (32 * u + (117 * u - u))
  have hb' := (Nat.mul_le_mul_left 64 hb).trans (wide_count_le hu)
  calc
    _ = 64 * b * (2 ^ (4800 * u) * 2 ^ e) := by dsimp [e]; ring
    _ ≤ 2 ^ (32 * u) * (2 ^ (4800 * u) * 2 ^ e) := Nat.mul_le_mul_right _ hb'
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; dsimp [e]; omega

private theorem wide_cost_le {u : ℕ} (hu : 4 ≤ u) :
    8 * ((9 + computableFunctionsLogBound (4800 * u) (polynomialRestrictionCutoff 16 (4800 * u))) *
      2 ^ (32 * (117 * u + 32 * u + u) + 48 * (32 * u + (117 * u - u)))) ≤
      2 ^ (11936 * u) := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (wide_description_le hu)).trans_eq ?_
  rw [← pow_add]
  congr 1
  omega

private theorem wide_budget_lt {a b c d x : ℕ} (hx : 0 < x) (ha : 8 * a ≤ x) (hb : 8 * b ≤ x)
    (hc : 4 * c ≤ x) (hd : 8 * d ≤ x) : a + b + c + d < x := by
  omega

/-- At arity `4800 * u` the budget forces at least `2 ^ (5200 * u)` gates for `u ≥ 4`.
Raising to the twelfth power gives the bound in terms of the input length. -/
public theorem pow_thirteen_of_wide_budget (u S b : ℕ) (hu : 4 ≤ u) (hb : b ≤ (4800 * u) ^ 2)
    (h : 2 ^ (4800 * u + 32 * u + 48 * (32 * u + (117 * u - u))) ≤
      8 ^ (32 * u) * 2 ^ (32 * (32 * u + u) + 48 * (117 * u - u)) * (2 * S + 1) +
      2 * 2 ^ (4800 * u) * 8 ^ (117 * u - u) * 2 ^ (48 * (32 * u)) * (2 * S + 1) +
      16 * 2 ^ (4800 * u) * 2 ^ (48 * (32 * u + (117 * u - u))) * b +
      (9 + computableFunctionsLogBound (4800 * u) (polynomialRestrictionCutoff 16 (4800 * u))) *
        2 ^ (32 * (117 * u + 32 * u + u) + 48 * (32 * u + (117 * u - u)))) :
    (2 ^ (4800 * u) : ℕ) ^ 13 ≤ S ^ 12 := by
  have hsize : 2 ^ (5200 * u) ≤ S := by
    by_contra! hsmall
    have hS : 2 * S + 1 ≤ 2 * 2 ^ (5200 * u) := by omega
    rw [show 4800 * u + 32 * u + 48 * (32 * u + (117 * u - u)) = 11936 * u by omega] at h
    exact Nat.not_lt_of_le h (wide_budget_lt (by positivity) (wide_output_le hu hS)
      (wide_prefix_le hu hS) (wide_reused_le hu hb) (wide_cost_le hu))
  calc
    _ ≤ (2 ^ (5200 * u) : ℕ) ^ 12 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hsize 12

end PNP.ReuseDepthSharp
