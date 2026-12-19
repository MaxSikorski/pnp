/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Averaging
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Shrinking a fixed family of MCSP cofactors

The essential-position count and the seed iteration adapt proofs from cslib-frontier's
`MCSP/FormulaLowerBound.lean` (copyright 2026 Uladzislau Artsemyeu, Apache-2.0).
We apply shrinkage to each fixed cofactor separately.
-/

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators Finset

private theorem essential_le {n : ℕ} (f : BooleanFunction n) (free : Finset (Fin n)) :
    (Restrictions.essentialPositions f free).card ≤ formulaSize f := by
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  let ess := Restrictions.essentialPositions f free
  have hpos (i : Fin n) (hi : i ∈ ess) : 1 ≤ F.leafSizeIn {i} := by
    obtain ⟨x, y, hxy, hne⟩ := (Restrictions.mem_essentialPositions.mp hi).2
    by_contra! h
    have hzero : F.leafSizeIn {i} = 0 := by omega
    apply hne
    rw [← hF x, ← hF y]
    exact (F.dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation)
      fun j hj => hxy j (by simpa using hj)
  calc ess.card = ∑ _i ∈ ess, (1 : ℕ) := by simp
       _ ≤ ∑ i ∈ ess, F.leafSizeIn {i} := Finset.sum_le_sum hpos
       _ = F.leafSizeIn ess := Formula.sum_leafSizeIn_singleton ess F
       _ ≤ F.leafSize := Formula.leafSizeIn_le_leafSize _ _
       _ = _ := hsize

-- Each essential free position must affect at least one of the restricted cofactors:
-- two tables agreeing on their results have the same circuit output.
private theorem free_le_cost {m : ℕ} {ι : Type} [Fintype ι] (F : ι → Formula signature (2 ^ m))
    (determines : ∀ x y, (∀ i, (F i).eval interpretation x = (F i).eval interpretation y) →
      PNP.MoreReuse.M m x = PNP.MoreReuse.M m y)
    (ρ : PartialAssignment (Fin (2 ^ m))) (center : BitString (2 ^ m)) (hc : ρ.Agrees center)
    (ha : PNP.MoreReuse.M m center = true) :
    ρ.free.card ≤ (∑ i, formulaSize ((F i).eval interpretation ∘ ρ.fill)) +
      computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  classical
  let s := polynomialRestrictionCutoff 16
  let ess := fun g : BooleanFunction (2 ^ m) => Restrictions.essentialPositions g ρ.free
  let piece := fun i => (F i).eval interpretation ∘ ρ.fill
  have fill (x : BitString (2 ^ m)) : ρ.free.piecewise x center = ρ.fill x := by
    funext i
    cases h : ρ i with
    | none => simp [PartialAssignment.mem_free, h]
    | some b => simp [PartialAssignment.mem_free, h, hc i b h]
  have loss := Restrictions.mcsp_slice_restriction_loss s m center ρ.free ha
  simp_rw [fill] at loss
  have sub : ess (PNP.MoreReuse.M m ∘ ρ.fill) ⊆ Finset.univ.biUnion (fun i => ess (piece i)) := by
    intro j hj
    obtain ⟨hfree, x, y, hxy, hne⟩ := Restrictions.mem_essentialPositions.mp hj
    by_contra h
    apply hne
    apply determines
    intro i
    by_contra hd
    exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Restrictions.mem_essentialPositions.mpr ⟨hfree, x, y, hxy, hd⟩⟩)
  exact loss.trans (Nat.add_le_add_right ((Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => essential_le (piece i) ρ.free))) _)

-- Peel off the first polynomial seed. The remaining rounds apply to its fixed restriction.
private theorem iterate_round {m d : ℕ} (hm : m ≠ 0) (b : Fin m) (a : ℚ≥0)
    (hround : ∀ f : BooleanFunction (2 ^ m), (𝔼 k : Fin d → BinaryField m,
      (formulaSize (f ∘ (polynomialRestriction hm k b).fill) : ℚ≥0)) ≤ a * formulaSize f + 4)
    (r : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ks : Fin r → Fin d → BinaryField m, (formulaSize (f ∘
      (polynomialRestrictions hm b (List.ofFn ks)).fill) : ℚ≥0)) ≤
        a ^ r * formulaSize f + 4 * ∑ j ∈ Finset.range r, a ^ j := by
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
            4 * ∑ j ∈ Finset.range r, a ^ j) :=
        Finset.expect_le_expect fun k _ => ih (f ∘ (polynomialRestriction hm k b).fill)
      _ ≤ a ^ r * (a * formulaSize f + 4) + 4 * ∑ j ∈ Finset.range r, a ^ j := by
        rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
        gcongr
        exact hround f
      _ = _ := by rw [pow_succ, Finset.sum_range_succ]; ring

/-- The one-round shrinkage factor `19 / 2 ^ 48`. -/
public abbrev rate : ℚ≥0 := 19 / 2 ^ 48

private theorem geom_le_two (r : ℕ) : (∑ j ∈ Finset.range r, rate ^ j) ≤ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum]
    calc
      _ ≤ (1 / 2 : ℚ≥0) * 2 + 1 := by
        have ha : rate ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) (by positivity)).2 (by norm_num)
        gcongr
      _ = _ := by norm_num

/-- Iterate the one-round estimate over `r` rounds; the additive costs sum to at most eight. -/
public theorem shrink_piece {m : ℕ} (hm : 32 < m) (r : ℕ) (F : Formula signature (2 ^ m)) :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m, (formulaSize (F.eval interpretation ∘
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill) : ℚ≥0)) ≤
        rate ^ r * F.leafSize + 8 := by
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
      (𝔼 k : Fin (2 ^ 48) → BinaryField m,
        (formulaSize (f ∘ (polynomialRestriction (by omega) k b).fill) : ℚ≥0)) ≤
        rate * formulaSize f + 4 := by
    change (𝔼 k : Fin (2 ^ 48) → BinaryField m,
      (formulaSize (f ∘ PartialAssignment.fill (fun i =>
        decode (polynomialHashWord (by omega) k ((BitString.equivFin m).symm i)))) : ℚ≥0)) ≤ _
    simpa only [hP3, rate] using expect_formulaSize_comp_hashFill_le
      (isKWiseIndependentHash_polynomialRestriction_words (d := 2 ^ 48) (by omega : m ≠ 0))
      decode (by norm_num [P] : 1 ≤ P) hn (by rw [hP3]; norm_cast) hfree
      (expect_decodeRestrictionWord_some_eq b) f
  have hsize : formulaSize (F.eval interpretation) ≤ F.leafSize := formulaSize_le (fun _ => rfl)
  refine (iterate_round (by omega) b rate hround r (F.eval interpretation)).trans ?_
  have hs : (4 : ℚ≥0) * (∑ j ∈ Finset.range r, rate ^ j) ≤ 8 :=
    (mul_le_mul_of_nonneg_left (geom_le_two r) (by positivity)).trans_eq (by norm_num)
  gcongr

/-- For a fixed determining family of formulas, the expected number of surviving positions
is bounded by the shrunk total leaf count, eight per cofactor, and the MCSP description cost. -/
public theorem fixed_family_shrinkage {m : ℕ} (hm : 32 < m) (r : ℕ) (hr : r ≤ m)
    {ι : Type} [Fintype ι] (F : ι → Formula signature (2 ^ m))
    (determines : ∀ x y, (∀ i, (F i).eval interpretation x = (F i).eval interpretation y) →
      PNP.MoreReuse.M m x = PNP.MoreReuse.M m y) :
    (2 : ℚ≥0) ^ m * ((2 ^ 32)⁻¹) ^ r ≤
      (19 / 2 ^ 48) ^ r * (∑ i, (F i).leafSize : ℕ) + 8 * Fintype.card ι +
        computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  classical
  let b : Fin m := ⟨32, hm⟩
  let ρ (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :=
    polynomialRestrictions (by omega) b (List.ofFn ks)
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  let cost i ks := (formulaSize ((F i).eval interpretation ∘ (ρ ks).fill) : ℚ≥0)
  have pointwise (ks) : ((ρ ks).free.card : ℚ≥0) ≤ (∑ i, cost i ks) + D := by
    have ha : PNP.MoreReuse.M m ((ρ ks).fill (fun _ => false)) = true := by
      apply GapMCSP.slice_yesSet_eq_true_iff.mpr
      apply (complexity_polynomialRestrictions_fill_false_le (by omega) b (List.ofFn ks)).trans
      simp only [List.length_ofFn, polynomialRestrictionCutoff, b]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) 1
    dsimp only [cost, D]
    exact_mod_cast free_le_cost F determines (ρ ks) _ (PartialAssignment.agrees_fill _ _) ha
  have avg := Finset.expect_le_expect (s := Finset.univ) fun ks _ => pointwise ks
  rw [Finset.expect_add_distrib, Fintype.expect_const, Finset.expect_sum_comm] at avg
  have per (i : ι) : (𝔼 ks, cost i ks) ≤ rate ^ r * (F i).leafSize + 8 := shrink_piece hm r (F i)
  have all := Finset.sum_le_sum (s := Finset.univ) fun i _ => per i
  have bound := avg.trans (add_le_add_left all (D : ℚ≥0))
  have live := expect_card_free_polynomialRestrictions_eq (d := 2 ^ 48) (by omega : m ≠ 0)
    (by decide) b r
  rw [← live]
  refine bound.trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℚ≥0)]

end PNP.ReuseMass
