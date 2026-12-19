/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepthSharp.Rounds
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import PNP.ReuseDepthSharp.OneRound
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Shrinking a formula and making a family constant

As in `PNP/ReuseMass/Shrinkage.lean`, the iteration adapts the proof from cslib-frontier's
`MCSP/FormulaLowerBound.lean` (copyright 2026 Uladzislau Artsemyeu, Apache-2.0).
We keep the geometric sum until the end so the additive cost stays within four.
We then follow `PNP/ReuseDepth/Kill.lean` and count surviving input occurrences in
a minimum formula for each remaining function.
-/

namespace PNP.ReuseDepthSharp

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators

-- Peel off the first polynomial seed. The remaining rounds apply to its fixed restriction.
private theorem iterate_wide {m d : ℕ} (hm : m ≠ 0) (b : Fin m) (a : ℚ≥0)
    (hround : ∀ f : BooleanFunction (2 ^ m), (𝔼 k : Fin d → BinaryField m,
      (formulaSize (f ∘ (polynomialRestriction hm k b).fill) : ℚ≥0)) ≤ a * formulaSize f + 2)
    (r : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ks : Fin r → Fin d → BinaryField m, (formulaSize (f ∘
      (polynomialRestrictions hm b (List.ofFn ks)).fill) : ℚ≥0)) ≤
        a ^ r * formulaSize f + 2 * ∑ j ∈ Finset.range r, a ^ j := by
  induction r generalizing f with
  | zero => simp [Function.comp_def]
  | succ r ih =>
    rw [Fin.expect_univ_cons]
    have split (k : Fin d → BinaryField m) (ks : Fin r → Fin d → BinaryField m) :
        f ∘ (polynomialRestrictions hm b (List.ofFn (Fin.cons k ks))).fill =
          (f ∘ (polynomialRestriction hm k b).fill) ∘
            (polynomialRestrictions hm b (List.ofFn ks)).fill := by
      funext x
      simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        fill_polynomialRestrictions, List.foldr_cons]
    simp_rw [split]
    calc
      _ ≤ 𝔼 k : Fin d → BinaryField m,
          (a ^ r * formulaSize (f ∘ (polynomialRestriction hm k b).fill) +
            2 * ∑ j ∈ Finset.range r, a ^ j) :=
        Finset.expect_le_expect fun k _ => ih (f ∘ (polynomialRestriction hm k b).fill)
      _ ≤ a ^ r * (a * formulaSize f + 2) + 2 * ∑ j ∈ Finset.range r, a ^ j := by
        rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
        gcongr
        exact hround f
      _ = _ := by rw [pow_succ, Finset.sum_range_succ]; ring

private theorem wide_geom_le_two (r : ℕ) {a : ℚ≥0} (ha : a ≤ 1 / 2) :
    (∑ j ∈ Finset.range r, a ^ j) ≤ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    calc
      _ ≤ (1 / 2 : ℚ≥0) * 2 + 1 := by
        gcongr
      _ = _ := by norm_num

/-- After `s` rounds the expected size is bounded by the original size times the
`s`th power of the one-round factor, plus four. -/
public theorem wide_shrink {m : ℕ} (hm : 32 < m) (s : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ks : Fin s → Fin (2 ^ 50) → BinaryField m, (formulaSize (f ∘
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill) : ℚ≥0)) ≤
        (8 / 2 ^ 48 : ℚ≥0) ^ s * formulaSize f + 4 := by
  let a : ℚ≥0 := 8 / 2 ^ 48
  let b : Fin m := ⟨32, hm⟩
  let P : ℚ≥0 := 2 ^ 16
  have hP2 : P ^ 2 = (2 : ℚ≥0) ^ 32 := (pow_mul 2 16 2).symm
  have hP3 : P ^ 3 = (2 : ℚ≥0) ^ 48 := (pow_mul 2 16 3).symm
  have hn : P ^ 2 ≤ ((2 ^ m : ℕ) : ℚ≥0) := by
    rw [hP2, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by decide) hm.le
  let decode := decodeRestrictionWord b
  have hfree : (𝔼 w : BitString m, if decode w = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹ := by
    simpa only [decode, hP2, b] using expect_decodeRestrictionWord_none b
  have hround (f : BooleanFunction (2 ^ m)) :
      (𝔼 k : Fin (2 ^ 50) → BinaryField m,
        (formulaSize (f ∘ (polynomialRestriction (by omega) k b).fill) : ℚ≥0)) ≤
        a * formulaSize f + 2 := by
    change (𝔼 k : Fin (2 ^ 50) → BinaryField m,
      (formulaSize (f ∘ PartialAssignment.fill (fun i =>
        decode (polynomialHashWord (by omega) k ((BitString.equivFin m).symm i)))) : ℚ≥0)) ≤ _
    simpa only [hP3, a] using round_shrink_eight
      (isKWiseIndependentHash_polynomialRestriction_words (d := 2 ^ 50) (by omega : m ≠ 0))
      decode (by norm_num [P] : 1 ≤ P) hn (by rw [hP3]; norm_num) hfree
      (expect_decodeRestrictionWord_some_eq b) f
  refine (iterate_wide (by omega) b a hround s f).trans ?_
  have ha : a ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by norm_num)
  exact add_le_add_right
    ((mul_le_mul_of_nonneg_left (wide_geom_le_two s ha) (by positivity : (0 : ℚ≥0) ≤ 2)).trans_eq
      (by norm_num)) _

open Classical in
private noncomputable def wide_varies {n : ℕ} (f : BooleanFunction n) : ℚ≥0 :=
  if ∃ x y, f x ≠ f y then 1 else 0

private theorem wide_varies_le {n : ℕ} (f : BooleanFunction n) :
    wide_varies f ≤ (formulaSize f : ℚ≥0) := by
  unfold wide_varies
  split
  · next h =>
    obtain ⟨x, y, hxy⟩ := h
    have hpos : 1 ≤ formulaSize f := by
      apply le_formulaSize_iff.mpr
      intro F hF
      by_contra! h
      apply hxy
      rw [← hF x, ← hF y]
      exact Formula.eval_eq_of_leafSize_eq_zero (Nat.lt_one_iff.mp h) interpretation x y
    exact_mod_cast hpos
  · exact zero_le

variable {m : ℕ} (hm : 32 < m)

private theorem expect_wide_varies_le (t : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ls : Fin t → Fin (2 ^ 50) → BinaryField m, wide_varies (f ∘
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ls)).fill)) ≤
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * formulaSize f := by
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  have avg := wide_free_weight hm t (fun i => F.leafSizeIn {i})
  simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ, hsize] at avg
  refine le_trans ?_ avg.le
  exact Finset.expect_le_expect fun _ _ =>
    (wide_varies_le _).trans (Nat.cast_le.mpr (formulaSize_comp_fill_le_leafSizeIn hF _))

private theorem wide_varies_after_split (k t : ℕ) (F : Formula signature (2 ^ m)) :
    (𝔼 cs : Fin (k + t) → Fin (2 ^ 50) → BinaryField m, wide_varies (F.eval interpretation ∘
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs)).fill)) ≤
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * ((8 / 2 ^ 48 : ℚ≥0) ^ k * F.leafSize + 4) := by
  let ρ {j : ℕ} (ks : Fin j → Fin (2 ^ 50) → BinaryField m) :=
    polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)
  let f := F.eval interpretation
  have per (ks : Fin k → Fin (2 ^ 50) → BinaryField m) :
      (𝔼 ls : Fin t → Fin (2 ^ 50) → BinaryField m, wide_varies (f ∘ (ρ (Fin.append ks ls)).fill)) ≤
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * formulaSize (f ∘ (ρ ks).fill) := by
    simp only [ρ, fun ls => (wide_append hm ks ls).1, ← Function.comp_assoc]
    exact expect_wide_varies_le hm t (f ∘ (ρ ks).fill)
  rw [← Fintype.expect_equiv (Fin.appendEquiv k t)
    (fun x => wide_varies (f ∘ (ρ (Fin.append x.1 x.2)).fill)) _ (fun _ => rfl),
    Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun ks _ => per ks).trans ?_
  rw [← Finset.mul_expect]
  have hsize : formulaSize f ≤ F.leafSize := formulaSize_le (fun _ => rfl)
  refine mul_le_mul_of_nonneg_left ((wide_shrink hm k f).trans ?_) (by positivity)
  gcongr

open Classical in
/-- We sum the chances of seeing two different answers over the whole family. -/
public theorem wide_nonconstant_le {r t : ℕ} (ht : t ≤ r) {ι : Type} [Fintype ι]
    (G : ι → Formula signature (2 ^ m)) :
    (𝔼 ks : Fin r → Fin (2 ^ 50) → BinaryField m,
      if ∃ i x y, (G i).eval interpretation
          ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill x) ≠
        (G i).eval interpretation
          ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill y)
      then (1 : ℚ≥0) else 0) ≤
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ t *
        ((8 / 2 ^ 48 : ℚ≥0) ^ (r - t) * (∑ i, (G i).leafSize : ℕ) + 4 * Fintype.card ι) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel]
  let f (ks : Fin (k + t) → Fin (2 ^ 50) → BinaryField m) i := (G i).eval interpretation ∘
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill
  calc
    _ ≤ 𝔼 ks, ∑ i, wide_varies (f ks i) := by
      refine Finset.expect_le_expect fun ks _ => ?_
      split
      · next h =>
        obtain ⟨i, x, y, hxy⟩ := h
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => wide_varies (f ks j))
          (fun _ _ => zero_le) (Finset.mem_univ i))
        unfold wide_varies
        rw [ite_eq_left (show ∃ x y, f ks i x ≠ f ks i y from ⟨x, y, hxy⟩)]
      · exact zero_le
    _ ≤ ∑ i, ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * ((8 / 2 ^ 48 : ℚ≥0) ^ k * (G i).leafSize + 4) := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun i _ => wide_varies_after_split hm k t (G i)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℚ≥0)]

end PNP.ReuseDepthSharp
