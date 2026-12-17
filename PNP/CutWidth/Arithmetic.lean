/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse

/-! # The cut-width budget at arity `99 * t` -/

namespace PNP.CutWidth

open Cslib.Circuits.Boolean Cslib.MCSP

-- Start at t = 33 and spend one more bit per step.
private theorem doubling (f : ℕ → ℕ) (e : ℕ) (base : f 33 ≤ 2 ^ e)
    (step : ∀ u, 33 ≤ u → f (u + 1) ≤ f u * 2) {t : ℕ} (ht : 33 ≤ t) :
    f t ≤ 2 ^ (t - 33 + e) := by
  induction t, ht using Nat.le_induction with
  | base => simpa using base
  | succ u hu ih =>
    refine (step u hu).trans ((Nat.mul_le_mul_right 2 ih).trans_eq ?_)
    rw [← pow_succ]; congr 1; omega

private theorem description_le {t : ℕ} (ht : 33 ≤ t) :
    computableFunctionsLogBound (99 * t) (polynomialRestrictionCutoff 16 (99 * t)) ≤
      2 ^ (3 * t - 3) := by
  let X (u : ℕ) := 99 * u + polynomialRestrictionCutoff 16 (99 * u) + 1
  have hx : X t ≤ 2 ^ (t + 55) := by
    rw [show t + 55 = t - 33 + 88 by omega]
    apply doubling X 88 (by decide) _ ht
    intro u hu
    -- In powers of u - 33, each coefficient on the right dominates the one on the left.
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    dsimp [X, polynomialRestrictionCutoff]
    ring_nf
    gcongr <;> decide
  have hlog : Nat.clog 2 (X t) ≤ t + 55 := (Nat.clog_le_iff_le_pow (by decide)).2 hx
  have hlinear : 2 * (t + 55) + 3 ≤ 2 ^ (t - 25) := by
    rw [show t - 25 = t - 33 + 8 by omega]
    exact doubling (fun u => 2 * (u + 55) + 3) 8 (by decide) (by intros; omega) ht
  unfold computableFunctionsLogBound
  calc
    _ ≤ X t * (2 * (t + 55) + 3) :=
      Nat.mul_le_mul (by dsimp [X]; omega) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlog) 3)
    _ ≤ 2 ^ (t + 55) * 2 ^ (t - 25) := Nat.mul_le_mul hx hlinear
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For `t ≥ 33` and `m = 99 t`, the caps `b ≤ m ^ 2` and `2 ^ k ≤ m` together fit the joint budget
`2 ^ k * (b + 1) ≤ 2 ^ (3 t - 5)`. -/
public theorem square_budget {t k b : ℕ} (ht : 33 ≤ t) (hb : b ≤ (99 * t) ^ 2)
    (hk : 2 ^ k ≤ 99 * t) : 2 ^ k * (b + 1) ≤ 2 ^ (3 * t - 5) := by
  have hm : 99 * t ≤ 2 ^ (t - 2) := by
    rw [show t - 2 = t - 33 + 31 by omega]
    exact doubling (fun u => 99 * u) 31 (by decide) (by intros; omega) ht
  have hpos : 0 < (99 * t) ^ 2 := by positivity
  calc
    _ ≤ 99 * t * (2 * (99 * t) ^ 2) := Nat.mul_le_mul hk (by omega)
    _ = 2 * (99 * t) ^ 3 := by ring
    _ ≤ 2 * (2 ^ (t - 2)) ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm 3)
    _ = _ := by rw [← pow_mul, ← pow_succ']; congr 1; omega

private theorem charges_le {t count : ℕ} (ht : 33 ≤ t) (hb : count ≤ 2 ^ (3 * t - 5)) :
    8 * count + computableFunctionsLogBound (99 * t) (polynomialRestrictionCutoff 16 (99 * t)) ≤
      2 ^ (3 * t - 1) := by
  have hcount : 8 * count ≤ 2 ^ (3 * t - 2) := calc
    _ ≤ 2 ^ 3 * 2 ^ (3 * t - 5) := Nat.mul_le_mul_left _ hb
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hD := (description_le ht).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 3 * t - 3 ≤ 3 * t - 2))
  refine (Nat.add_le_add hcount hD).trans_eq ?_
  rw [← mul_two, ← pow_succ]; congr 1; omega

/-- After paying for the fixed versions and the description, at least half the free bits
remain. Clearing the shrinkage factor gives the bound on `2 ^ k` times circuit size. -/
public theorem size_of_budget {t k b S : ℕ} (ht : 33 ≤ t)
    (hb : 2 ^ k * (b + 1) ≤ 2 ^ (3 * t - 5))
    (h : (2 : ℚ≥0) ^ (99 * t) * ((2 ^ 32)⁻¹) ^ (3 * t) ≤
      (19 / 2 ^ 48) ^ (3 * t) * ((2 ^ k * (2 * S + 1) : ℕ) : ℚ≥0) +
      8 * ((2 ^ k * (b + 1) : ℕ) : ℚ≥0) +
      computableFunctionsLogBound (99 * t) (polynomialRestrictionCutoff 16 (99 * t))) :
    2 ^ (132 * t) ≤ 2 ^ k * S := by
  let D := computableFunctionsLogBound (99 * t) (polynomialRestrictionCutoff 16 (99 * t))
  let count := 2 ^ k * (b + 1)
  let L := 2 ^ k * (2 * S + 1)
  change _ ≤ (19 / 2 ^ 48) ^ (3 * t) * (L : ℚ≥0) + 8 * count + D at h
  rw [inv_pow, ← pow_mul, show 99 * t = 3 * t + 32 * (3 * t) by omega, pow_add,
    mul_inv_cancel_right₀ (by positivity)] at h
  have ha : (19 / (2 : ℚ≥0) ^ 48) ^ (3 * t) ≤ (2 ^ (131 * t))⁻¹ := by
    rw [pow_mul, pow_mul, ← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_pow, inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num
  have hcost : (8 : ℚ≥0) * count + D ≤ 2 ^ (3 * t - 1) := by
    exact_mod_cast charges_le ht hb
  have half : (2 : ℚ≥0) ^ (3 * t - 1) ≤ (2 ^ (131 * t))⁻¹ * L := by
    apply (add_le_add_iff_right ((2 : ℚ≥0) ^ (3 * t - 1))).mp
    calc
      _ = (2 : ℚ≥0) ^ (3 * t) := by rw [← mul_two, ← pow_succ]; congr 1; omega
      _ ≤ (19 / 2 ^ 48) ^ (3 * t) * L + (8 * count + D) := by
        simpa only [add_assoc] using h
      _ ≤ _ := add_le_add (by gcongr) hcost
  have cleared : (2 : ℚ≥0) ^ (134 * t - 1) ≤ L := calc
    _ = (2 : ℚ≥0) ^ (3 * t - 1) * 2 ^ (131 * t) := by rw [← pow_add]; congr 1; omega
    _ ≤ ((2 ^ (131 * t))⁻¹ * (L : ℚ≥0)) * 2 ^ (131 * t) :=
      mul_le_mul_of_nonneg_right half (by positivity)
    _ = _ := by rw [mul_comm _ (L : ℚ≥0), inv_mul_cancel_right₀ (by positivity)]
  have hnat : 2 ^ (134 * t - 1) ≤ L := by exact_mod_cast cleared
  have hA : 2 ^ k ≤ 2 ^ (132 * t) :=
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans hb).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hfour : 4 * 2 ^ (132 * t) ≤ 2 ^ (134 * t - 1) := by
    change 2 ^ 2 * 2 ^ (132 * t) ≤ _
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL : L = 2 * (2 ^ k * S) + 2 ^ k := by dsimp [L]; ring
  omega

end PNP.CutWidth
