/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth

/-!
# Averaging over the remaining rounds

We fix the first rounds and split according to whether they fixed every position in a
given set. When they did, we apply the formula shrinkage estimate to the restricted function.
-/

namespace PNP.ReuseSupport

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP PNP.LimitedReuse
open scoped BigOperators

/-- A bound on the formula size when all of `U` is fixed suffices. Otherwise we count
the positions that stay free through both stages. -/
public theorem expect_after_prefix_of_good {m : ℕ} (hm : 32 < m) (q r : ℕ) (hr : q + r ≤ m)
    (U : Finset (Fin (2 ^ m))) (L : ℕ) (ks : Fin q → Fin (2 ^ 48) → BinaryField m)
    (hgood : Disjoint U (PNP.ReuseDepth.rounds hm ks).free →
      formulaSize (PNP.MoreReuse.M m ∘ (PNP.ReuseDepth.rounds hm ks).fill) ≤ L) :
    (𝔼 ls : Fin r → Fin (2 ^ 48) → BinaryField m,
      ((PNP.ReuseDepth.rounds hm (Fin.append ks ls)).free.card : ℚ≥0)) ≤
      (19 / 2 ^ 48 : ℚ≥0) ^ r * (L : ℚ≥0) + 8 +
        computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) +
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ r *
          (if Disjoint U (PNP.ReuseDepth.rounds hm ks).free then 0
            else ((PNP.ReuseDepth.rounds hm ks).free.card : ℚ≥0)) := by
  by_cases h : Disjoint U (PNP.ReuseDepth.rounds hm ks).free
  · rw [ite_eq_left h, mul_zero, add_zero]
    let f := PNP.MoreReuse.M m ∘ (PNP.ReuseDepth.rounds hm ks).fill
    have cost (ls : Fin r → Fin (2 ^ 48) → BinaryField m) :
        ((PNP.ReuseDepth.rounds hm (Fin.append ks ls)).free.card : ℚ≥0) ≤
          (formulaSize (f ∘ (PNP.ReuseDepth.rounds hm ls).fill) : ℚ≥0) +
            computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
      have hcost := PNP.ReuseDepth.card_free_le_description hm hr (Fin.append ks ls)
      rw [(PNP.ReuseDepth.rounds_append hm ks ls).1, ← Function.comp_assoc] at hcost
      exact (Nat.cast_le.mpr hcost).trans_eq (Nat.cast_add _ _)
    refine (Finset.expect_le_expect fun ls _ => cost ls).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    have hf : (formulaSize f : ℚ≥0) ≤ L := Nat.cast_le.mpr (hgood h)
    refine add_le_add ((PNP.ReuseDepth.shrink_rounds hm r f).trans ?_) le_rfl
    exact add_le_add (mul_le_mul_of_nonneg_left hf (by positivity)) le_rfl
  · rw [ite_eq_right h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hfree (ls : Fin r → Fin (2 ^ 48) → BinaryField m) :
        ((PNP.ReuseDepth.rounds hm (Fin.append ks ls)).free.card : ℚ≥0) =
          ((∑ i ∈ (PNP.ReuseDepth.rounds hm ls).free,
            (if i ∈ (PNP.ReuseDepth.rounds hm ks).free then 1 else 0) : ℕ) : ℚ≥0) := by
      rw [(PNP.ReuseDepth.rounds_append hm ks ls).2, Finset.sum_boole, Nat.cast_id,
        Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [Finset.expect_congr rfl fun ls _ => hfree ls]
    simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id,
      Finset.univ_inter, Finset.inter_comm] using
        (PNP.ReuseDepth.expect_sum_free hm r
          (fun i => if i ∈ (PNP.ReuseDepth.rounds hm ks).free then 1 else 0)).le

end PNP.ReuseSupport
