/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
import all PNP.ReuseDepth.Survival
import PNP.ReuseDepth.Witness
import all CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Averaging
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import PNP.ReuseDepthSharp.Arithmetic
import PNP.ReuseDepthSharp.OneRound
import PNP.ReuseDepthSharp.Rounds
import PNP.ReuseDepthSharp.Shrink
import PNP.ReuseDepthSharp.Count

/-!
# Sharp reuse depth one at the cubic MCSP cutoff

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?), take a De Morgan circuit with `S` gates deciding the cubic MCSP slice on `N = 2 ^ m`
bits. At reuse depth one, no reused gate feeds another, even indirectly. For `m = 4800 u`
and `u ≥ 4`, if at most `m ^ 2` gates are reused, each read any number of times, then
`N ^ 13 ≤ S ^ 12`. For the same circuit class as in `PNP/ReuseDepth.lean`, the exponent
rises from `15 / 14` (at `m = 5859 u`) to `13 / 12` (at `m = 4800 u`). We impose no cut-width
or reuse-mass cap.

Write `b` for the number of reused gates, `p = 2 ^ (-32)`, `a = 8 / 2 ^ 48`, `T = 2 S + 1`,
`V = N * p ^ (r + s)` and `D = computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`.
For `32 < m`, `t ≤ r` and `4 * (r + s) ≤ m`, the budget is

`V ≤ p ^ r * a ^ s * T + 9 + D + 2 * V * p ^ t * (a ^ (r - t) * T + 8 * b)`.

We take `r = 117 u`, `t = u` and `s = 32 u`, so `4 (r + s) = 596 u ≤ 4800 u`.

Cut at the reused gates. Their formulas depend only on the inputs and together with the
cut output have at most `2 S + 1` input leaves. We shrink the reused gates' formulas for
`r - t` rounds. For any gate to stay nonconstant, a leaf of a smallest formula for its
remaining function must survive the last `t` prefix rounds. When all these gates become
constant, we plug their values into the cut output and shrink it for `s` fresh rounds.
Filling every free bit with zero gives an accepted table. Since at most `2 ^ D` tables pass,
the number of free bits exceeds the restricted formula size by at most `D`. We pay for
prefixes that leave a reused gate nonconstant using the second moment of the free count.

We sharpen cslib-frontier's public one-round factor from `19 / P ^ 3` to `8 / P ^ 3`, where
`P = 2 ^ 16`. Its averaging proof cuts a formula into blocks of at most `d` leaves, where `d` is
the independence, and the public estimate assumes only `P ^ 3 ≤ d` and rounds its constant up.
We rerun that proof with four times the independence, `d = 2 ^ 50 = 4 P ^ 3`, so a formula with
`L` leaves needs at most `L / P ^ 3 + 1` blocks. Adding twice that count to `6 L / P ^ 3` gives
`8 L / P ^ 3 + 2`. The price is four times the coefficients per round, hence `4 * (r + s) ≤ m`.
The proof of this estimate adapts cslib-frontier's code (copyright 2026 Uladzislau Artsemyeu,
Apache-2.0). As the library notes, the block decomposition follows Hirahara and Santhanam
(2017), after Impagliazzo, Meka and Zuckerman (2012). With `19 / 2 ^ 48` and the cubic cutoff,
the best exponent this argument reaches at reuse depth one is about `1.078 < 13 / 12` by our
paper calculation, outside Lean. That is why `PNP/ReuseDepth.lean` does not reach `13 / 12`.

The argument is ours (2026-12-17). We checked the paper argument by hand before writing the
Lean statement. We know of no published statement of it, but we have not checked priority.
A circuit with `b` reused gates is a formula with `b` nondeterministic bits in the sense of
Klauck (2007, *One-way communication complexity and the Nečiporuk lower bound on formula size*,
SIAM J. Comput.).

Locality check by hand, outside Lean. Unit-cost oracle gates break the one-round estimate,
which both the shrink step and the kill step use. One bottom validity query in the merge tree
behind `PNP.Locality.not_MCSPHardLocal`, with its two reused header constants, taken alone has
reuse depth one. It accepts the zero completion and at most `2 ^ D` settings of the `K` table
bits it reads. After one round it still depends on at least `K * 2 ^ (-32) - D` free bits on
average, far more for large `K` than the allowed `(8 / 2 ^ 48) * K + 2`. The bound `2 S + 1`
also assumes fan-in at most two. Thus the argument does not prove the false `MCSPHardLocal`.
Separately, the whole tree nests reused gates and so fails the hypothesis `DepthOne`.

The `m ^ 2` target is the same `N ^ (13 / 12)` bound for circuits with up to `m ^ 2` reused gates
and no limit on how often each is read. We reach its exponent only at reuse depth one, and only
at the arities `m = 4800 u` with `u ≥ 4`.

NOT proved here is any bound for circuits in which a reused gate feeds another reused gate
(reuse depth two or more, where the merge-tree oracle circuits live). By our paper estimate,
not checked in Lean, this restriction method with cslib-frontier's shrinkage exponent `3 / 2`
cannot reach `13 / 12` at depth two at all. We also do not prove any stated size bound above
`m ^ 2` reused gates on this schedule,
the `m ^ 2` target at unrestricted depth, `MCSPHard`, any lower bound for unrestricted
circuits, or anything about whether P equals NP. The witness circuits share only constants
and contain a formula for the same function, so they give no new lower bound for it.
-/

@[expose] public section

namespace PNP.ReuseDepthSharp

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP PNP.LimitedReuse PNP.ReuseDepth
open Cslib.BitString
open scoped BigOperators

/-- `r` rounds of cslib-frontier's polynomial restriction with `2 ^ 50` coefficients per round,
four times as many as `PNP.ReuseDepth.rounds`. An entry stays free in a round when the first
32 hash bits are zero. -/
noncomputable def wideRounds {m r : ℕ} (hm : 32 < m) (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :
    PartialAssignment (Fin (2 ^ m)) :=
  polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)

/-- One round with `4 P ^ 3`-wise independence shrinks a formula by `8 / P ^ 3`, with additive
cost `2`. The proof is cslib-frontier's proof of `expect_formulaSize_comp_hashFill_le` (copyright
2026 Uladzislau Artsemyeu, Apache-2.0), run with four times the independence that lemma assumes
and without rounding the constant up. -/
theorem expect_formulaSize_comp_hashFill_le_eight {n : ℕ} {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {h : ι → Fin n → Y} {d : ℕ}
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 1 ≤ P) (hn : P ^ 2 ≤ n) (hdP : 4 * P ^ 3 ≤ d)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
      (8 / P ^ 3) * formulaSize f + 2 := by
  exact round_shrink_eight hh decode hP hn hdP hp hq f

/-- A prefix takes precedence over the remaining rounds. Only bits free in both stay free. -/
theorem wideRounds_append {m : ℕ} (hm : 32 < m) {r s : ℕ}
    (ks : Fin r → Fin (2 ^ 50) → BinaryField m) (ls : Fin s → Fin (2 ^ 50) → BinaryField m) :
    (wideRounds hm (Fin.append ks ls)).fill = (wideRounds hm ks).fill ∘ (wideRounds hm ls).fill ∧
    (wideRounds hm (Fin.append ks ls)).free =
      (wideRounds hm ks).free ∩ (wideRounds hm ls).free := by
  have eq (j : ℕ) : wideRounds (r := j) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq (r + s), eq r, eq s]
  exact wide_append hm ks ls

/-- Each address survives with probability `2 ^ (-32 r)`, whatever its weight. -/
theorem expect_sum_free_wide {m : ℕ} (hm : 32 < m) (r : ℕ) (w : Fin (2 ^ m) → ℕ) :
    (𝔼 ks : Fin r → Fin (2 ^ 50) → BinaryField m,
      ((∑ i ∈ (wideRounds hm ks).free, w i : ℕ) : ℚ≥0)) =
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ r * (∑ i, w i : ℕ) := by
  have eq : wideRounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact wide_free_weight hm r w

/-- The additive cost of two per round sums to at most four by the geometric series. -/
theorem shrink_wideRounds {m : ℕ} (hm : 32 < m) (s : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ks : Fin s → Fin (2 ^ 50) → BinaryField m,
      (formulaSize (f ∘ (wideRounds hm ks).fill) : ℚ≥0)) ≤
        (8 / 2 ^ 48 : ℚ≥0) ^ s * formulaSize f + 4 := by
  have eq : wideRounds (r := s) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact wide_shrink hm s f

open Classical in
/-- After `r - t` rounds take a minimum formula for each remaining function. For any of them
to stay nonconstant, at least one input leaf must survive the last `t` rounds. -/
theorem kill_wideRounds {m : ℕ} (hm : 32 < m) {r t : ℕ} (ht : t ≤ r) {ι : Type} [Fintype ι]
    (G : ι → Formula signature (2 ^ m)) :
    (𝔼 ks : Fin r → Fin (2 ^ 50) → BinaryField m,
      if ∃ i x y, (G i).eval interpretation ((wideRounds hm ks).fill x) ≠
          (G i).eval interpretation ((wideRounds hm ks).fill y) then (1 : ℚ≥0) else 0) ≤
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ t *
        ((8 / 2 ^ 48 : ℚ≥0) ^ (r - t) * (∑ i, (G i).leafSize : ℕ) + 4 * Fintype.card ι) := by
  have eq : wideRounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact wide_nonconstant_le hm ht G

/-- Distinct addresses survive independently in pairs, so the variance of the free count
is at most its mean. -/
theorem expect_card_free_sq_le_wide {m : ℕ} (hm : 32 < m) (r : ℕ) :
    (𝔼 ks : Fin r → Fin (2 ^ 50) → BinaryField m, ((wideRounds hm ks).free.card : ℚ≥0) ^ 2) ≤
      (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) ^ 2 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r := by
  have eq : wideRounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact wide_free_square_le hm r

/-- Charge bad prefixes twice the mean free count. The second moment bounds the excess
by one bit on average. -/
theorem bad_free_le_wide {m : ℕ} (hm : 32 < m) (r : ℕ)
    (bad : (Fin r → Fin (2 ^ 50) → BinaryField m) → Prop) [DecidablePred bad] :
    (𝔼 ks, if bad ks then ((wideRounds hm ks).free.card : ℚ≥0) else 0) ≤
      2 * (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) * (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) + 1 := by
  have eq : wideRounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact wide_bad_free hm r bad

/-- Four times the coefficients fit the cubic cutoff when `4 * r ≤ m`. The zero completion
then passes, so the free count is at most the restricted formula size plus the description cost. -/
theorem card_free_le_description_wide {m : ℕ} (hm : 32 < m) {r : ℕ} (hr : 4 * r ≤ m)
    (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :
    (wideRounds hm ks).free.card ≤ formulaSize (PNP.MoreReuse.M m ∘ (wideRounds hm ks).fill) +
      computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  have eq : wideRounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact wide_free_le_description hm hr ks

/-- **Sharp reuse depth one budget.** The 32-bit prefix fits because `32 < m`, which also
gives `(2 ^ 16) ^ 2 ≤ N` for shrinkage. At depth one the reused gates' formulas are independent
of the guesses. Since `t ≤ r`, we shrink them for `r - t` rounds and use the last `t` to make
them constant before shrinking the output for `s` fresh rounds. With four times the coefficients,
at most `m / 4` rounds keep the zero completion within the cubic cutoff. There is no cap on
reused gates or their reads. Divide by `2 ^ (32 * (r + s + t) + 48 * (s + (r - t)))` to
recover the displayed budget above. -/
theorem depthOne_budget_sharp {m : ℕ} (hm : 32 < m) (r s t : ℕ) (ht : t ≤ r)
    (hrs : 4 * (r + s) ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m))) (hd : DepthOne c) :
    2 ^ (m + 32 * t + 48 * (s + (r - t))) ≤
      8 ^ s * 2 ^ (32 * (s + t) + 48 * (r - t)) * (2 * c.size + 1) +
      2 * 2 ^ m * 8 ^ (r - t) * 2 ^ (48 * s) * (2 * c.size + 1) +
      16 * 2 ^ m * 2 ^ (48 * (s + (r - t))) * (reusedGates c).card +
      (9 + computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) *
        2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) := by
  classical
  let p := ((2 : ℚ≥0) ^ 32)⁻¹
  let a := (8 / 2 ^ 48 : ℚ≥0)
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  let T := 2 * c.size + 1
  -- With all guesses false we can fix both the gate formulas and the output leaf positions.
  let τ : reusedGates c → Bool := fun _ => false
  let G := fun g : reusedGates c => GuessCheck.expand c (reusedGates c) τ g.val
  let Y := GuessCheck.cut c (reusedGates c) τ (c.outputs 0)
  let bad (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :=
    ∃ i x y, (G i).eval interpretation ((wideRounds hm ks).fill x) ≠
      (G i).eval interpretation ((wideRounds hm ks).fill y)
  let live {j : ℕ} (ks : Fin j → Fin (2 ^ 50) → BinaryField m) :=
    ((wideRounds hm ks).free.card : ℚ≥0)
  let leaves (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :=
    (Y.leafSizeIn (wideRounds hm ks).free : ℚ≥0)
  -- Estimate the average over the fresh rounds with the prefix fixed.
  have per (ks : Fin r → Fin (2 ^ 50) → BinaryField m) :
      (𝔼 ls : Fin s → Fin (2 ^ 50) → BinaryField m, live (Fin.append ks ls)) ≤
        a ^ s * leaves ks + 4 + D + p ^ s * (if bad ks then live ks else 0) := by
    by_cases h : bad ks
    · -- Charge every surviving bit when some gate is still nonconstant.
      rw [ite_eq_left h]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have hfree (ls : Fin s → Fin (2 ^ 50) → BinaryField m) :=
        (wideRounds_append hm ks ls).2
      simp only [live, hfree]
      simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id,
        Finset.univ_inter, Finset.inter_comm] using
          (expect_sum_free_wide hm s (fun i => if i ∈ (wideRounds hm ks).free then 1 else 0)).le
    -- Otherwise read each constant from the zero completion and shrink the cut output.
    rw [ite_eq_right h, mul_zero, add_zero]
    let f := PNP.MoreReuse.M m ∘ (wideRounds hm ks).fill
    let ν := fun i : reusedGates c =>
      (G i).eval interpretation ((wideRounds hm ks).fill (fun _ => false))
    have hν : f = (GuessCheck.cut c (reusedGates c) ν (c.outputs 0)).eval interpretation ∘
        (wideRounds hm ks).fill := by
      apply output_eq_cut_of_constant c hc
      intro g x
      rw [← expand_computes_of_depthOne hd τ g.property]
      exact of_not_not fun ne => h ⟨g, x, fun _ => false, ne⟩
    have hf : (formulaSize f : ℚ≥0) ≤ leaves ks := by
      rw [hν]
      unfold leaves Y
      rw [cut_leafSizeIn_congr c _ τ ν]
      exact Nat.cast_le.mpr (formulaSize_comp_fill_le_leafSizeIn (fun _ => rfl) _)
    have cost (ls : Fin s → Fin (2 ^ 50) → BinaryField m) :
        live (Fin.append ks ls) ≤ (formulaSize (f ∘ (wideRounds hm ls).fill) : ℚ≥0) + D := by
      have hcost := card_free_le_description_wide hm hrs (Fin.append ks ls)
      rw [(wideRounds_append hm ks ls).1, ← Function.comp_assoc] at hcost
      exact (Nat.cast_le.mpr hcost).trans_eq (Nat.cast_add _ _)
    refine (Finset.expect_le_expect fun ls _ => cost ls).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    exact add_le_add_left ((shrink_wideRounds hm s f).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hf (by positivity)) _)) _
  -- Use the same leaf budget for the output and for all the reused gates together.
  have pieces : (∑ i, (G i).leafSize) + Y.leafSize ≤ T := pieces_leafSize_le c τ
  have out : (𝔼 ks, leaves ks) ≤ p ^ r * T := by
    have h := expect_sum_free_wide hm r (fun i => Y.leafSizeIn {i})
    simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ] at h
    exact h.trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans pieces)) (by positivity))
  have failed : (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) ≤
      p ^ t * (a ^ (r - t) * T + 4 * (reusedGates c).card) := by
    have h := kill_wideRounds hm ht G
    rw [Fintype.card_coe] at h
    refine h.trans ?_
    have hG := (Nat.le_add_right _ _).trans pieces
    gcongr
  have hp : p ^ s ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by norm_num))
  -- Split the full average into the prefix and the independent final rounds.
  have sharp : (2 : ℚ≥0) ^ m * p ^ (r + s) ≤ p ^ r * a ^ s * T + 5 + D +
      2 * (2 ^ m * p ^ (r + s)) * p ^ t * (a ^ (r - t) * T + 4 * (reusedGates c).card) := by
    have mean : (𝔼 ks : Fin (r + s) → Fin (2 ^ 50) → BinaryField m, live ks) =
        2 ^ m * p ^ (r + s) :=
      PNP.ReuseDepth.expect_card_free_polynomialRestrictions_eq (d := 2 ^ 50)
        (by omega : m ≠ 0) (by norm_num) ⟨32, hm⟩ (r + s)
    refine mean.ge.trans ?_
    rw [← Fintype.expect_equiv (Fin.appendEquiv r s)
      (fun x => live (Fin.append x.1 x.2)) _ (fun _ => rfl), Fintype.expect_prod_type]
    refine (Finset.expect_le_expect fun ks _ => per ks).trans ?_
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
    have loss := (bad_free_le_wide hm r bad).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left failed (by positivity)) 1)
    refine (add_le_add (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left out (by positivity)) _) _)
        (mul_le_mul_of_nonneg_left loss (by positivity))).trans ?_
    change a ^ s * (p ^ r * T) + 4 + D + p ^ s * (2 * (2 ^ m * p ^ r) *
      (p ^ t * (a ^ (r - t) * T + 4 * (reusedGates c).card)) + 1) ≤ _
    rw [mul_add (p ^ s), mul_one, pow_add]
    refine (add_le_add_right (add_le_add_right hp _) _).trans_eq ?_
    ring
  -- Allow the same additive costs as in the original depth-one budget.
  have budget : (2 : ℚ≥0) ^ m * p ^ (r + s) ≤ p ^ r * a ^ s * T + 9 + D +
      2 * (2 ^ m * p ^ (r + s)) * p ^ t * (a ^ (r - t) * T + 8 * (reusedGates c).card) := by
    refine sharp.trans ?_
    gcongr <;> norm_num
  -- Clear denominators before passing back to natural numbers.
  have bound : (2 : ℚ≥0) ^ (m + 32 * t + 48 * (s + (r - t))) ≤
      8 ^ s * 2 ^ (32 * (s + t) + 48 * (r - t)) * T +
      2 * 2 ^ m * 8 ^ (r - t) * 2 ^ (48 * s) * T +
      16 * 2 ^ m * 2 ^ (48 * (s + (r - t))) * (reusedGates c).card +
      (9 + D) * 2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) := by
    have h := mul_le_mul_of_nonneg_right budget
      (show (0 : ℚ≥0) ≤ 2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) by positivity)
    simp only [p, a, Nat.mul_add, pow_add, pow_mul, div_pow, inv_pow] at h ⊢
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_) <;> field_simp
    ring
  exact_mod_cast bound

/-- At `m = 4800 u`, use `117 u` prefix rounds, the last `u` to make the reused gates constant,
then `32 u` output rounds. For `u ≥ 4` the budget forces the size bound when at most `m ^ 2`
gates are reused. -/
theorem pow_thirteen_of_budget (u S b : ℕ) (hu : 4 ≤ u) (hb : b ≤ (4800 * u) ^ 2)
    (h : 2 ^ (4800 * u + 32 * u + 48 * (32 * u + (117 * u - u))) ≤
      8 ^ (32 * u) * 2 ^ (32 * (32 * u + u) + 48 * (117 * u - u)) * (2 * S + 1) +
      2 * 2 ^ (4800 * u) * 8 ^ (117 * u - u) * 2 ^ (48 * (32 * u)) * (2 * S + 1) +
      16 * 2 ^ (4800 * u) * 2 ^ (48 * (32 * u + (117 * u - u))) * b +
      (9 + computableFunctionsLogBound (4800 * u) (polynomialRestrictionCutoff 16 (4800 * u))) *
        2 ^ (32 * (117 * u + 32 * u + u) + 48 * (32 * u + (117 * u - u)))) :
    (2 ^ (4800 * u) : ℕ) ^ 13 ≤ S ^ 12 := by
  exact pow_thirteen_of_wide_budget u S b hu hb h

/-- **Sharp reuse depth one.** For `m = 4800 u` with `u ≥ 4`, a De Morgan circuit of reuse depth
one deciding the cubic MCSP slice on `N = 2 ^ m` bits with at most the target count of `m ^ 2`
reused gates, each read any number of times, has `S` gates with `N ^ 13 ≤ S ^ 12`. -/
theorem pow_thirteen_depthOne (u : ℕ) (hu : 4 ≤ u)
    (c : Circuit signature (2 ^ (4800 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (4800 * u))))
    (hd : DepthOne c) (hb : (reusedGates c).card ≤ (4800 * u) ^ 2) :
    (2 ^ (4800 * u) : ℕ) ^ 13 ≤ c.size ^ 12 := by
  exact pow_thirteen_of_budget u c.size _ hu hb
    (depthOne_budget_sharp (by omega) (117 * u) (32 * u) u (by omega) (by omega) c hc hd)

/-- The same bound for infinitely many arities. -/
theorem frequently_pow_thirteen_depthOne :
    ∃ᶠ m in Filter.atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M m)) → DepthOne c →
        (reusedGates c).card ≤ m ^ 2 → (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  apply Filter.frequently_atTop.2
  intro n
  exact ⟨4800 * (n + 4), by omega, pow_thirteen_depthOne (n + 4) (by omega)⟩

/-- No circuit meeting these hypotheses can fall strictly below the size bound. -/
theorem not_lt_pow_thirteen_depthOne (u : ℕ) (hu : 4 ≤ u)
    (c : Circuit signature (2 ^ (4800 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (4800 * u))))
    (hd : DepthOne c) (hb : (reusedGates c).card ≤ (4800 * u) ^ 2) :
    ¬ c.size ^ 12 < 2 ^ (4800 * u * 13) := by
  simpa only [pow_mul] using (pow_thirteen_depthOne u hu c hc hd hb).not_gt

/-- A formula circuit meets both hypotheses at every arity in the schedule. -/
theorem exists_circuit_meets_depthOne_caps_sharp (u : ℕ) (hu : 4 ≤ u) :
    ∃ c : Circuit signature (2 ^ (4800 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (4800 * u))) ∧ DepthOne c ∧
        (reusedGates c).card ≤ (4800 * u) ^ 2 := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (PNP.MoreReuse.M (4800 * u))
  refine ⟨F.toCircuit, hF.toCircuit, depthOne_toCircuit F, ?_⟩
  rw [reusedGates_toCircuit, Finset.card_empty]
  exact (show 0 < (4800 * u) ^ 2 by positivity).le

/-- Start with a formula for the slice and append `m ^ 2` true gates. AND each into the
output `N` times. This exceeds the caps of guess and check, more reuse, reuse mass, cut width
and the hybrid. The circuit lies inside the original depth-one class. Only the exponent changes.
Only constants are shared, so duplicating each at every read removes all reuse at a cost of
at most `2 S + 1` extra gates. So it shows only that our hypotheses allow circuits the caps of
every earlier rung reject; we state no witness whose reused gates are nonconstant. The circuit
contains a formula for the same function, so it gives no new lower bound for it. -/
theorem exists_circuit_beyond_earlier_caps_sharp (u : ℕ) (hu : 4 ≤ u) :
    ∃ c : Circuit signature (2 ^ (4800 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (4800 * u))) ∧ DepthOne c ∧
        (reusedGates c).card = (4800 * u) ^ 2 ∧
        (∀ g ∈ reusedGates c, 2 ^ (4800 * u) ≤ readCount c (.gate g)) ∧
        4800 * u < 3 * (reusedGates c).card ∧
        2 ^ (300 * (4800 * u / 396) - 7) <
          (reusedGates c).card + PNP.ReuseMass.reusedFanOut c ∧
        (∀ k, PNP.CutWidth.CutWidthLE c k → (4800 * u) ^ 2 ≤ k) ∧
        (∀ H ⊆ reusedGates c, 6 * H.card ≤ 4800 * u →
          2 ^ (86 * (4800 * u / 564)) < 128 * PNP.ReuseMass.lightMass c H) := by
  exact exists_chain_beyond_caps (4800 * u) (by omega) (PNP.MoreReuse.M (4800 * u))

end PNP.ReuseDepthSharp
