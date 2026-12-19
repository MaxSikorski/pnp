/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth.Moments
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import PNP.ReuseMass.Shrinkage
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# When do the shared formulas become constant?

We first shrink each formula. With those rounds fixed, we choose a smallest formula for
the remaining function. If two completions still give different answers after the last
rounds, at least one input leaf of that formula must have survived.
-/

namespace PNP.ReuseDepth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators

open Classical in
private noncomputable def varies {n : ℕ} (f : BooleanFunction n) : ℚ≥0 :=
  if ∃ x y, f x ≠ f y then 1 else 0

private theorem varies_le {n : ℕ} (f : BooleanFunction n) :
    varies f ≤ (formulaSize f : ℚ≥0) := by
  unfold varies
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

private theorem expect_varies_le (t : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ls : Fin t → Fin (2 ^ 48) → BinaryField m, varies (f ∘
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ls)).fill)) ≤
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * formulaSize f := by
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  have avg := expect_free_weight hm t (fun i => F.leafSizeIn {i})
  simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ, hsize] at avg
  refine le_trans ?_ avg.le
  exact Finset.expect_le_expect fun _ _ =>
    (varies_le _).trans (Nat.cast_le.mpr (formulaSize_comp_fill_le_leafSizeIn hF _))

private theorem varies_after_split (k t : ℕ) (F : Formula signature (2 ^ m)) :
    (𝔼 cs : Fin (k + t) → Fin (2 ^ 48) → BinaryField m, varies (F.eval interpretation ∘
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs)).fill)) ≤
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * ((19 / 2 ^ 48 : ℚ≥0) ^ k * F.leafSize + 8) := by
  let ρ {j : ℕ} (ks : Fin j → Fin (2 ^ 48) → BinaryField m) :=
    polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)
  let f := F.eval interpretation
  have per (ks : Fin k → Fin (2 ^ 48) → BinaryField m) :
      (𝔼 ls : Fin t → Fin (2 ^ 48) → BinaryField m, varies (f ∘ (ρ (Fin.append ks ls)).fill)) ≤
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * formulaSize (f ∘ (ρ ks).fill) := by
    simp only [ρ, fun ls => (restrictions_append hm ks ls).1, ← Function.comp_assoc]
    exact expect_varies_le hm t (f ∘ (ρ ks).fill)
  rw [← Fintype.expect_equiv (Fin.appendEquiv k t)
    (fun x => varies (f ∘ (ρ (Fin.append x.1 x.2)).fill)) _ (fun _ => rfl),
    Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun ks _ => per ks).trans ?_
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (PNP.ReuseMass.shrink_piece hm k F) (by positivity)

open Classical in
/-- We sum the chances of seeing two different answers over the whole family. -/
public theorem expect_nonconstant_le {r t : ℕ} (ht : t ≤ r) {ι : Type} [Fintype ι]
    (G : ι → Formula signature (2 ^ m)) :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m,
      if ∃ i x y, (G i).eval interpretation
          ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill x) ≠
        (G i).eval interpretation
          ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill y)
      then (1 : ℚ≥0) else 0) ≤
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ t *
        ((19 / 2 ^ 48 : ℚ≥0) ^ (r - t) * (∑ i, (G i).leafSize : ℕ) + 8 * Fintype.card ι) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [Nat.add_sub_cancel]
  let f (ks : Fin (k + t) → Fin (2 ^ 48) → BinaryField m) i := (G i).eval interpretation ∘
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill
  calc
    _ ≤ 𝔼 ks, ∑ i, varies (f ks i) := by
      refine Finset.expect_le_expect fun ks _ => ?_
      split
      · next h =>
        obtain ⟨i, x, y, hxy⟩ := h
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => varies (f ks j))
          (fun _ _ => zero_le) (Finset.mem_univ i))
        unfold varies
        rw [ite_eq_left (show ∃ x y, f ks i x ≠ f ks i y from ⟨x, y, hxy⟩)]
      · exact zero_le
    _ ≤ ∑ i, ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * ((19 / 2 ^ 48 : ℚ≥0) ^ k * (G i).leafSize + 8) := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_le_sum fun i _ => varies_after_split hm k t (G i)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℚ≥0)]

end PNP.ReuseDepth
