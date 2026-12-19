/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.MCSP.FormulaLowerBound

/-!
# The budget for reuse depth one at arity `5859 * u`

If the circuit has fewer than `2 ^ (6278 * u)` gates, the four terms in the budget cover
at most `1/8`, `1/64`, `1/4` and `1/2` of the left side. We bound the description length
by comparing powers of two before taking the ceiling of the logarithm.
-/

namespace PNP.ReuseDepth

open Cslib.Circuits.Boolean Cslib.MCSP

private theorem growth_le (f : ℕ → ℕ) (e : ℕ) (base : f 1 ≤ 2 ^ e)
    (step : ∀ u, 1 ≤ u → f (u + 1) ≤ f u * 2 ^ e) {u : ℕ} (hu : 1 ≤ u) :
    f u ≤ 2 ^ (e * u) := by
  induction u, hu using Nat.le_induction with
  | base => simpa using base
  | succ u hu ih =>
    rw [Nat.mul_succ, pow_add]
    exact (step u hu).trans (Nat.mul_le_mul_right _ ih)

private theorem ratio_le (c k e : ℕ) (base : c * 19 ^ k ≤ 2 ^ e)
    (step : 19 ^ k ≤ 2 ^ e) {u : ℕ} (hu : 1 ≤ u) :
    c * 19 ^ (k * u) ≤ 2 ^ (e * u) := by
  apply growth_le (fun v => c * 19 ^ (k * v)) e (by simpa using base) _ hu
  intro v _
  rw [Nat.mul_succ, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul_left _ step

private theorem count_le {u : ℕ} (hu : 1 ≤ u) :
    64 * (5859 * u) ^ 2 ≤ 2 ^ (32 * u) := by
  apply growth_le (fun v => 64 * (5859 * v) ^ 2) 32 (by decide) _ hu
  intro v hv
  calc
    _ ≤ 64 * (5859 * (v * 2)) ^ 2 := by gcongr; omega
    _ = 64 * (5859 * v) ^ 2 * 4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

-- At u = 1 this coefficient is exactly one more than the cutoff.
private abbrev coefficient : ℕ := 1472072658586928340969690470

private theorem description_growth {u : ℕ} (hu : 1 ≤ u) :
    2 * (9 + coefficient * u ^ 3 * (185 + 6 * u)) ≤ 2 ^ (99 * u) := by
  apply growth_le (fun v => 2 * (9 + coefficient * v ^ 3 * (185 + 6 * v))) 99
    (by decide) _ hu
  intro v hv
  calc
    _ ≤ 2 * (9 * 16 + coefficient * (v * 2) ^ 3 * ((185 + 6 * v) * 2)) := by
      gcongr <;> omega
    _ = 2 * (9 + coefficient * v ^ 3 * (185 + 6 * v)) * 16 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

private theorem description_le {u : ℕ} (hu : 1 ≤ u) :
    2 * (9 + computableFunctionsLogBound (5859 * u)
      (polynomialRestrictionCutoff 16 (5859 * u))) ≤ 2 ^ (99 * u) := by
  let m := 5859 * u
  let s := polynomialRestrictionCutoff 16 m
  have h2 : u ≤ u ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left u hu
  have h3 : u ^ 2 ≤ u ^ 3 := by
    simpa only [Nat.mul_one, pow_succ u 2] using Nat.mul_le_mul_left (u ^ 2) hu
  have hs : s + 1 ≤ coefficient * u ^ 3 := by
    dsimp [m, s, coefficient, polynomialRestrictionCutoff]
    nlinarith only [hu, h2, h3]
  have hx : m + s + 1 ≤ 2 ^ (91 + 3 * u) := calc
    _ ≤ 2 ^ 91 * u ^ 3 := by unfold coefficient at hs; dsimp [m]; omega
    _ ≤ 2 ^ 91 * (2 ^ u) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = _ := by rw [pow_add, mul_comm 3 u, pow_mul]
  have hlog : Nat.clog 2 (m + s + 1) ≤ 91 + 3 * u := (Nat.clog_le_iff_le_pow (by decide)).2 hx
  have hc : 2 * Nat.clog 2 (m + s + 1) + 3 ≤ 185 + 6 * u := by omega
  refine le_trans ?_ (description_growth hu)
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul hs hc) 9)

private theorem output_le {u S : ℕ} (hu : 1 ≤ u) (hS : 2 * S + 1 ≤ 2 * 2 ^ (6278 * u)) :
    8 * (19 ^ (36 * u) * 2 ^ (32 * (36 * u + u) + 48 * (144 * u - u)) * (2 * S + 1)) ≤
      2 ^ (14483 * u) := by
  let e := 32 * (36 * u + u) + 48 * (144 * u - u)
  have ha := ratio_le 16 36 157 (by decide) (by decide) hu
  calc
    _ ≤ 8 * (19 ^ (36 * u) * 2 ^ e * (2 * 2 ^ (6278 * u))) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hS)
    _ = 16 * 19 ^ (36 * u) * (2 ^ e * 2 ^ (6278 * u)) := by ring
    _ ≤ 2 ^ (157 * u) * (2 ^ e * 2 ^ (6278 * u)) := Nat.mul_le_mul_right _ ha
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; dsimp [e]; omega

private theorem leaves_le {u S : ℕ} (hu : 1 ≤ u) (hS : 2 * S + 1 ≤ 2 * 2 ^ (6278 * u)) :
    64 * (2 * 2 ^ (5859 * u) * 19 ^ (144 * u - u) * 2 ^ (48 * (36 * u)) * (2 * S + 1)) ≤
      2 ^ (14483 * u) := by
  have ha := ratio_le 256 143 618 (by decide +kernel) (by decide +kernel) hu
  rw [show 144 * u - u = 143 * u by omega]
  calc
    _ ≤ 64 * (2 * 2 ^ (5859 * u) * 19 ^ (143 * u) * 2 ^ (48 * (36 * u)) *
          (2 * 2 ^ (6278 * u))) :=
      Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hS)
    _ = 256 * 19 ^ (143 * u) * (2 ^ (5859 * u) * 2 ^ (48 * (36 * u)) * 2 ^ (6278 * u)) := by
      ring
    _ ≤ 2 ^ (618 * u) * (2 ^ (5859 * u) * 2 ^ (48 * (36 * u)) * 2 ^ (6278 * u)) :=
      Nat.mul_le_mul_right _ ha
    _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega

private theorem reused_le {u b : ℕ} (hu : 1 ≤ u) (hb : b ≤ (5859 * u) ^ 2) :
    4 * (16 * 2 ^ (5859 * u) * 2 ^ (48 * (36 * u + (144 * u - u))) * b) ≤
      2 ^ (14483 * u) := by
  let e := 48 * (36 * u + (144 * u - u))
  have hb' := (Nat.mul_le_mul_left 64 hb).trans (count_le hu)
  calc
    _ = 64 * b * (2 ^ (5859 * u) * 2 ^ e) := by dsimp [e]; ring
    _ ≤ 2 ^ (32 * u) * (2 ^ (5859 * u) * 2 ^ e) := Nat.mul_le_mul_right _ hb'
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; dsimp [e]; omega

private theorem cost_le {u : ℕ} (hu : 1 ≤ u) :
    2 * ((9 + computableFunctionsLogBound (5859 * u) (polynomialRestrictionCutoff 16 (5859 * u))) *
      2 ^ (32 * (144 * u + 36 * u + u) + 48 * (36 * u + (144 * u - u)))) ≤
      2 ^ (14483 * u) := by
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ (description_le hu)).trans_eq ?_
  rw [← pow_add]
  congr 1
  omega

private theorem budget_lt {a b c d x : ℕ} (hx : 0 < x) (ha : 8 * a ≤ x) (hb : 64 * b ≤ x)
    (hc : 4 * c ≤ x) (hd : 2 * d ≤ x) : a + b + c + d < x := by
  omega

/-- At the given numbers of rounds, the budget forces at least `2 ^ (6278 * u)` gates.
Taking fourteenth powers gives the stated exponent. -/
public theorem pow_fifteen_of_depth_budget (u S b : ℕ) (hu : 1 ≤ u) (hb : b ≤ (5859 * u) ^ 2)
    (h : 2 ^ (5859 * u + 32 * u + 48 * (36 * u + (144 * u - u))) ≤
      19 ^ (36 * u) * 2 ^ (32 * (36 * u + u) + 48 * (144 * u - u)) * (2 * S + 1) +
      2 * 2 ^ (5859 * u) * 19 ^ (144 * u - u) * 2 ^ (48 * (36 * u)) * (2 * S + 1) +
      16 * 2 ^ (5859 * u) * 2 ^ (48 * (36 * u + (144 * u - u))) * b +
      (9 + computableFunctionsLogBound (5859 * u) (polynomialRestrictionCutoff 16 (5859 * u))) *
        2 ^ (32 * (144 * u + 36 * u + u) + 48 * (36 * u + (144 * u - u)))) :
    (2 ^ (5859 * u) : ℕ) ^ 15 ≤ S ^ 14 := by
  have hsize : 2 ^ (6278 * u) ≤ S := by
    by_contra! hsmall
    have hS : 2 * S + 1 ≤ 2 * 2 ^ (6278 * u) := by omega
    rw [show 5859 * u + 32 * u + 48 * (36 * u + (144 * u - u)) = 14483 * u by omega] at h
    exact Nat.not_lt_of_le h (budget_lt (by positivity) (output_le hu hS) (leaves_le hu hS)
      (reused_le hu hb) (cost_le hu))
  calc
    _ ≤ (2 ^ (6278 * u) : ℕ) ^ 14 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hsize 14

end PNP.ReuseDepth
