/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The cost of the cut output

We shrink the output on fresh rounds when the prefix makes every reused gate constant.
For all other prefixes together, we use the second moment of the free count.
-/

namespace PNP.ReuseDepthH

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth PNP.ReuseDepth
open scoped BigOperators

private theorem mean_free {m : ℕ} (hm : 32 < m) (q : ℕ) :
    (𝔼 k : Fin q → Fin (2 ^ 48) → BinaryField m, ((rounds hm k).free.card : ℚ≥0)) =
      2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q := by
  have h := expect_sum_free hm q (fun _ => 1)
  rw [mul_comm]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
    Nat.cast_id, Nat.cast_pow, Nat.cast_ofNat] using h

open Classical in
/-- We charge a bad prefix once, after all the layers and before the final rounds. -/
public theorem output_cost_le {m R s : ℕ} (hm : 32 < m) (fit : R + s ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (B : (Fin R → Fin (2 ^ 48) → BinaryField m) → Prop)
    (hconst : ∀ k, ¬ B k → ∀ g : reusedGates c, ∀ x,
      c.program.trace interpretation ((rounds hm k).fill x) (.gate g.val) =
        c.program.trace interpretation ((rounds hm k).fill (fun _ => false)) (.gate g.val)) :
    (2 : ℚ≥0) ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ (R + s) ≤
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ R * (19 / 2 ^ 48 : ℚ≥0) ^ s * (2 * (c.size : ℚ≥0) + 1) +
      9 + (computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) : ℚ≥0) +
      2 * (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ (R + s)) *
        (𝔼 k, if B k then (1 : ℚ≥0) else 0) := by
  let p := ((2 : ℚ≥0) ^ 32)⁻¹
  let a := (19 / 2 ^ 48 : ℚ≥0)
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  let τ : reusedGates c → Bool := fun _ => false
  let Y := cut c (reusedGates c) τ (c.outputs 0)
  let live {j : ℕ} (k : Fin j → Fin (2 ^ 48) → BinaryField m) :=
    ((rounds hm k).free.card : ℚ≥0)
  let leaves (k : Fin R → Fin (2 ^ 48) → BinaryField m) :=
    (Y.leafSizeIn (rounds hm k).free : ℚ≥0)
  have per (k : Fin R → Fin (2 ^ 48) → BinaryField m) :
      (𝔼 l : Fin s → Fin (2 ^ 48) → BinaryField m, live (Fin.append k l)) ≤
        a ^ s * leaves k + 8 + D + p ^ s * (if B k then live k else 0) := by
    by_cases h : B k
    · -- On a bad prefix, count the free bits that survive the last rounds.
      rw [ite_eq_left h]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have hfree (l : Fin s → Fin (2 ^ 48) → BinaryField m) := (rounds_append hm k l).2
      simp only [live, hfree]
      simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id,
        Finset.univ_inter, Finset.inter_comm] using
          (expect_sum_free hm s (fun i => if i ∈ (rounds hm k).free then 1 else 0)).le
    rw [ite_eq_right h, mul_zero, add_zero]
    let f := PNP.MoreReuse.M m ∘ (rounds hm k).fill
    let ν := fun g : reusedGates c =>
      c.program.trace interpretation ((rounds hm k).fill (fun _ => false)) (.gate g.val)
    have hν : f = (cut c (reusedGates c) ν (c.outputs 0)).eval interpretation ∘
        (rounds hm k).fill := output_eq_cut_of_constant c hc _ ν (hconst k h)
    have hf : (formulaSize f : ℚ≥0) ≤ leaves k := by
      rw [hν]
      unfold leaves Y
      rw [cut_leafSizeIn_congr c _ τ ν]
      exact Nat.cast_le.mpr (formulaSize_comp_fill_le_leafSizeIn (fun _ => rfl) _)
    have cost (l : Fin s → Fin (2 ^ 48) → BinaryField m) :
        live (Fin.append k l) ≤ (formulaSize (f ∘ (rounds hm l).fill) : ℚ≥0) + D := by
      have hcost := card_free_le_description hm fit (Fin.append k l)
      rw [(rounds_append hm k l).1, ← Function.comp_assoc] at hcost
      exact (Nat.cast_le.mpr hcost).trans_eq (Nat.cast_add _ _)
    refine (Finset.expect_le_expect fun l _ => cost l).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    exact add_le_add_left ((shrink_rounds hm s f).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hf (by positivity)) _)) _
  have out : (𝔼 k, leaves k) ≤ p ^ R * (2 * (c.size : ℚ≥0) + 1) := by
    have h := expect_sum_free hm R (fun i => Y.leafSizeIn {i})
    simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ] at h
    refine h.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hY : Y.leafSize ≤ 2 * c.size + 1 :=
      (Nat.le_add_left _ _).trans (pieces_leafSize_le c τ)
    exact_mod_cast hY
  have hp : p ^ s ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by norm_num))
  refine (mean_free hm (R + s)).ge.trans ?_
  rw [← Fintype.expect_equiv (Fin.appendEquiv R s)
    (fun z => live (Fin.append z.1 z.2)) _ (fun _ => rfl), Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun k _ => per k).trans ?_
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  refine (add_le_add (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left out (by positivity)) _) _)
      (mul_le_mul_of_nonneg_left (bad_free_le hm R B) (by positivity))).trans ?_
  rw [mul_add (p ^ s), mul_one, pow_add]
  refine (add_le_add_right (add_le_add_right hp _) _).trans_eq ?_
  unfold a p D
  ring

end PNP.ReuseDepthH
