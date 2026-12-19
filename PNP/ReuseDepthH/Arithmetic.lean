/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.MCSP.FormulaLowerBound

/-!
# The two-layer schedule

If the circuit has fewer than `2 ^ (116480 * u)` gates, each of the three shrinkage
terms covers at most one eighth of the left side. The description cost and the two terms in
the number of reused gates together cover at most half. We bound the latter costs by
induction starting at four.
-/

namespace PNP.ReuseDepthH

open Cslib.Circuits.Boolean Cslib.MCSP
open scoped BigOperators

-- Use blocks of four to keep the powers of 19 small in the numerical checks.
private theorem blocks_le {c k e : ℕ} (n d q : ℕ) (hd : c * 19 ^ d ≤ 2 ^ q)
    (hk : k = 4 * n + d) (he : 17 * n + q ≤ e) : c * 19 ^ k ≤ 2 ^ e := by
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num : 0 < 2) he)
  rw [hk, pow_add, pow_add, pow_mul, pow_mul, mul_left_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num : 19 ^ 4 ≤ 2 ^ 17) n) hd

private theorem ratio_le {c k e u : ℕ} (hc : 1 ≤ c) (hu : 1 ≤ u)
    (base : c * 19 ^ k ≤ 2 ^ e) : c * 19 ^ (k * u) ≤ 2 ^ (e * u) := by
  have h : c ≤ c ^ u := by simpa using Nat.pow_le_pow_right hc hu
  rw [pow_mul, pow_mul]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [← mul_pow]
  exact Nat.pow_le_pow_left base u

-- One more than the cubic cutoff at u = 1.
private abbrev coefficient : ℕ := 10911138351051554571617311896962

private theorem description_growth {u : ℕ} (hu : 4 ≤ u) :
    2 * (9 + coefficient * u ^ 3 * (211 + 6 * u) + 32 * (114240 * u) ^ 2) ≤
      2 ^ (32 * u) := by
  induction u, hu using Nat.le_induction with
  | base => norm_num [coefficient]
  | succ u hu ih =>
    rw [Nat.mul_succ 32, pow_add]
    calc
      _ ≤ 2 * (9 * 16 + coefficient * (u * 2) ^ 3 * ((211 + 6 * u) * 2) +
          128 * (114240 * (u * 2)) ^ 2) := by gcongr <;> omega
      _ = 2 * (9 + coefficient * u ^ 3 * (211 + 6 * u) + 32 * (114240 * u) ^ 2) *
          16 := by ring
      _ ≤ _ := Nat.mul_le_mul ih (by norm_num)

private theorem description_le {u b : ℕ} (hu : 4 ≤ u) (hb : b ≤ (114240 * u) ^ 2) :
    2 * (9 + computableFunctionsLogBound (114240 * u)
      (polynomialRestrictionCutoff 16 (114240 * u)) + 32 * b) ≤ 2 ^ (32 * u) := by
  let m := 114240 * u
  let s := polynomialRestrictionCutoff 16 m
  have h1 : 1 ≤ u := by omega
  have h2 : u ≤ u ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left u h1
  have h3 : u ^ 2 ≤ u ^ 3 := by
    simpa only [Nat.mul_one, pow_succ u 2] using Nat.mul_le_mul_left (u ^ 2) h1
  have hs : s + 1 ≤ coefficient * u ^ 3 := by
    dsimp [m, s, coefficient, polynomialRestrictionCutoff]
    nlinarith only [h1, h2, h3]
  have hx : m + s + 1 ≤ 2 ^ (104 + 3 * u) := calc
    _ ≤ 2 ^ 104 * u ^ 3 := by unfold coefficient at hs; dsimp [m]; omega
    _ ≤ 2 ^ 104 * (2 ^ u) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = _ := by rw [pow_add, mul_comm 3 u, pow_mul]
  have hlog : Nat.clog 2 (m + s + 1) ≤ 104 + 3 * u :=
    (Nat.clog_le_iff_le_pow (by norm_num)).2 hx
  have hc : 2 * Nat.clog 2 (m + s + 1) + 3 ≤ 211 + 6 * u := by omega
  refine le_trans ?_ (description_growth hu)
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul hs hc) 9) (Nat.mul_le_mul_left 32 hb))

private theorem output_le {u S : ℕ} (hu : 1 ≤ u) (hS : 2 * S + 1 ≤ 2 * 2 ^ (116480 * u)) :
    8 * (19 ^ (191 * u) * 2 ^ (168256 * u) * (2 * S + 1)) ≤ 2 ^ (285552 * u) := by
  have base : 16 * 19 ^ 191 ≤ 2 ^ 816 := by
    apply blocks_le 47 3 17 <;> norm_num
  have ha := ratio_le (by norm_num) hu base
  calc
    _ ≤ 8 * (19 ^ (191 * u) * 2 ^ (168256 * u) * (2 * 2 ^ (116480 * u))) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hS)
    _ = 16 * 19 ^ (191 * u) * (2 ^ (168256 * u) * 2 ^ (116480 * u)) := by ring
    _ ≤ 2 ^ (816 * u) * (2 ^ (168256 * u) * 2 ^ (116480 * u)) := Nat.mul_le_mul_right _ ha
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

private theorem layer_le {u S k e d : ℕ} (hu : 1 ≤ u) (hS : 2 * S + 1 ≤ 2 * 2 ^ (116480 * u))
    (base : 32 * 19 ^ k ≤ 2 ^ e) (gap : e + d = 54832) :
    8 * (2 * 2 ^ (114240 * u) * 19 ^ (k * u) * 2 ^ (d * u) * (2 * S + 1)) ≤
      2 ^ (285552 * u) := by
  have ha := ratio_le (by norm_num) hu base
  calc
    _ ≤ 8 * (2 * 2 ^ (114240 * u) * 19 ^ (k * u) * 2 ^ (d * u) * (2 * 2 ^ (116480 * u))) :=
      Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left _ hS)
    _ = 32 * 19 ^ (k * u) * (2 ^ (114240 * u) * 2 ^ (d * u) * 2 ^ (116480 * u)) := by ring
    _ ≤ 2 ^ (e * u) * (2 ^ (114240 * u) * 2 ^ (d * u) * 2 ^ (116480 * u)) :=
      Nat.mul_le_mul_right _ ha
    _ = _ := by
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      have := congrArg (· * u) gap
      rw [add_mul] at this
      omega

private theorem rest_le {u b : ℕ} (hu : 4 ≤ u) (hb : b ≤ (114240 * u) ^ 2) :
    2 * ((9 + computableFunctionsLogBound (114240 * u)
        (polynomialRestrictionCutoff 16 (114240 * u))) * 2 ^ (285520 * u) +
      2 * (16 * 2 ^ (114240 * u) * 2 ^ (171280 * u) * b)) ≤ 2 ^ (285552 * u) := by
  rw [mul_assoc 16 _ (2 ^ (171280 * u)),
    ← pow_add, show 114240 * u + 171280 * u = 285520 * u by omega]
  refine le_trans ?_ (Nat.mul_le_mul_right (2 ^ (285520 * u)) (description_le hu hb) |>.trans_eq
    (by rw [← pow_add]; congr 1; omega))
  exact le_of_eq (by ring)

private theorem budget_lt {a b c d f x : ℕ} (hx : 0 < x)
    (ha : 8 * a ≤ x) (hb : 8 * b ≤ x) (hc : 8 * c ≤ x) (hd : 2 * (d + 2 * f) ≤ x) :
    a + d + (b + f + (c + f)) < x := by omega

/-- The budget for two layers forces the power bound for every `u ≥ 4`. -/
public theorem pow_fifty_two_of_schedule (u S b : ℕ) (hu : 4 ≤ u) (hb : b ≤ (114240 * u) ^ 2)
    (e : ℕ → ℕ) (he0 : e 0 = 0) (he1 : e 1 = 2663 * u) (he2 : e 2 = 3378 * u)
    (h : let r := fun i : ℕ => if i = 0 then 2663 * u else 715 * u
         let t := fun _ : ℕ => u
         let L := e 2 + 191 * u
         let J := 48 * L
         2 ^ (114240 * u + J) ≤
           19 ^ (191 * u) * 2 ^ (J - 16 * (191 * u)) * (2 * S + 1) +
           (9 + computableFunctionsLogBound (114240 * u)
             (polynomialRestrictionCutoff 16 (114240 * u))) * 2 ^ (J + 32 * L) +
           ∑ i ∈ Finset.range 2,
             (2 * 2 ^ (114240 * u) * 19 ^ (r i - t i) *
               2 ^ (J - (48 * (r i - t i) + 32 * (e i + t i))) * (2 * S + 1) +
              16 * 2 ^ (114240 * u) * 2 ^ (J - 32 * t i) * b)) :
    (2 ^ (114240 * u) : ℕ) ^ 52 ≤ S ^ 51 := by
  have hsize : 2 ^ (116480 * u) ≤ S := by
    by_contra! hsmall
    have hS : 2 * S + 1 ≤ 2 * 2 ^ (116480 * u) := by omega
    have h1 : 1 ≤ u := by omega
    have first : 32 * 19 ^ 2662 ≤ 2 ^ 11328 := by
      apply blocks_le 665 2 14 <;> norm_num
    have second : 32 * 19 ^ 714 ≤ 2 ^ 3040 := by
      apply blocks_le 178 2 14 <;> norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he0, he1, he2,
      one_ne_zero, ↓reduceIte] at h
    rw [show 3378 * u + 191 * u = 3569 * u by omega,
      show 48 * (3569 * u) = 171312 * u by omega,
      show 114240 * u + 171312 * u = 285552 * u by omega,
      show 171312 * u - 16 * (191 * u) = 168256 * u by omega,
      show 171312 * u + 32 * (3569 * u) = 285520 * u by omega,
      show 2663 * u - u = 2662 * u by omega, show 715 * u - u = 714 * u by omega,
      show 171312 * u - (48 * (2662 * u) + 32 * u) = 43504 * u by omega,
      show 171312 * u - (48 * (714 * u) + 32 * (2663 * u + u)) = 51792 * u by omega,
      show 171312 * u - 32 * u = 171280 * u by omega] at h
    exact Nat.not_lt_of_le h (budget_lt (by positivity) (output_le h1 hS)
      (layer_le (d := 43504) h1 hS first (by norm_num))
      (layer_le (d := 51792) h1 hS second (by norm_num)) (rest_le hu hb))
  calc
    _ ≤ (2 ^ (116480 * u) : ℕ) ^ 51 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hsize 51

end PNP.ReuseDepthH
