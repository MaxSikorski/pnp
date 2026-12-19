/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import CslibFrontier.Computability.Circuit.Support
public import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
import PNP.ReuseDepth.Survival
import PNP.DieThenShrink.Rounds

/-!
# Pairs of free positions

Counting all ordered pairs gives the second moment of the free count. Restricting the first
position to a set bounds the free count on seeds that leave some position of that set free.
-/

namespace PNP.DieThenShrink

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString PNP.LimitedReuse
open scoped BigOperators

variable {m : ℕ} (hm : 32 < m) {d : ℕ} (hd : 2 ≤ d)
include hd

-- Distinct positions survive independently. For a repeated position we add its own chance.
private theorem expect_surviving_pair_le (r : ℕ) (i j : Fin (2 ^ m)) :
    let X (ks : Fin r → Fin d → BinaryField m) (k : Fin (2 ^ m)) : ℚ≥0 :=
      if k ∈ (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free then 1 else 0
    let z := ((2 : ℚ≥0) ^ 32)⁻¹ ^ r
    (𝔼 ks, X ks i * X ks j) ≤ z ^ 2 + (if i = j then z else 0) := by
  intro X z
  by_cases h : i = j
  · subst j
    have diag (ks) : X ks i * X ks i = X ks i := by
      unfold X
      split <;> simp
    simp only [diag, ↓reduceIte]
    have mean : (𝔼 ks, X ks i) = z :=
      PNP.ReuseDepth.expect_survival (d := d) (by omega) (by omega) ⟨32, hm⟩ r i
    rw [mean]
    exact le_add_of_nonneg_left (by positivity)
  rw [ite_eq_right h, add_zero]
  exact (PNP.ReuseDepth.expect_pair_survival (d := d) (by omega) hd ⟨32, hm⟩ r h).le

/-- The mean square of the free count is at most the square of its mean plus its mean. -/
private theorem expect_free_square_le_any (r : ℕ) :
    (𝔼 ks : Fin r → Fin d → BinaryField m,
      ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0) ^ 2) ≤
      (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) ^ 2 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r := by
  let free (ks : Fin r → Fin d → BinaryField m) :=
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free
  let X ks (i : Fin (2 ^ m)) : ℚ≥0 := if i ∈ free ks then 1 else 0
  have count (ks) : ((free ks).card : ℚ≥0) ^ 2 = ∑ i, ∑ j, X ks i * X ks j := by
    rw [sq, ← Finset.sum_mul_sum]
    simp [X]
  change (𝔼 ks, ((free ks).card : ℚ≥0) ^ 2) ≤ _
  simp_rw [count, Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => expect_surviving_pair_le hm hd r i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

/-- On any event, the free count contributes at most twice its mean times the probability
of the event, plus one. -/
public theorem bad_free_le_any (r : ℕ)
    (bad : (Fin r → Fin d → BinaryField m) → Prop) [DecidablePred bad] :
    (𝔼 ks, if bad ks then
      ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0) else 0) ≤
        2 * (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) * (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) + 1 := by
  let F (ks : Fin r → Fin d → BinaryField m) :=
    ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0)
  let μ := 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r
  have mean : (𝔼 ks, F ks) = μ := by
    simpa [F, μ, mul_comm] using expect_free_weight_any (d := d) hm (by omega) r (fun _ => 1)
  have second : (𝔼 ks, F ks ^ 2) ≤ μ ^ 2 + μ := expect_free_square_le_any hm hd r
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

/-- When a free position lies in `U`, pair it with every free position. Summing over
all possible first positions in `U` bounds the contribution of these seeds to the mean. -/
public theorem free_hit_le_any {q : ℕ} (U : Finset (Fin (2 ^ m))) :
    (𝔼 ks : Fin q → Fin d → BinaryField m,
      if Disjoint U (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free
      then (0 : ℚ≥0)
      else ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free.card : ℚ≥0)) ≤
        U.card * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q * (1 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q) := by
  let free (ks : Fin q → Fin d → BinaryField m) :=
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free
  let X ks (i : Fin (2 ^ m)) : ℚ≥0 := if i ∈ free ks then 1 else 0
  have point (ks) :
      (if Disjoint U (free ks) then (0 : ℚ≥0) else ((free ks).card : ℚ≥0)) ≤
        ∑ i ∈ U, ∑ j, X ks i * X ks j := by
    split_ifs with h
    · positivity
    obtain ⟨i, hiU, hif⟩ := Finset.not_disjoint_iff.mp h
    have hcard : ((free ks).card : ℚ≥0) = ∑ j, X ks i * X ks j := by
      rw [← Finset.mul_sum, show X ks i = 1 from ite_eq_left hif, one_mul]
      simp [X]
    rw [hcard]
    exact Finset.single_le_sum (f := fun i => ∑ j, X ks i * X ks j)
      (fun _ _ => by positivity) hiU
  refine (Finset.expect_le_expect fun ks _ => point ks).trans ?_
  simp_rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => expect_surviving_pair_le hm hd q i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

end PNP.DieThenShrink
