/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CutWidth
public import PNP.Hybrid
public import PNP.LimitedReuse.GuessCheck
import PNP.ReuseMass.Args
import PNP.ReuseMass.Shrinkage
import PNP.ReuseDepth.Cut
import all PNP.ReuseDepth.Survival
import PNP.ReuseDepth.Moments
import PNP.ReuseDepth.Kill
import PNP.ReuseDepth.Arithmetic
import PNP.ReuseDepth.TrueChain
import PNP.ReuseDepth.Witness
import CslibFrontier.Computability.MCSP.PolynomialRestriction
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Reuse depth one at the cubic MCSP cutoff

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?), we say a circuit has reuse depth one if no reused gate feeds another, even indirectly.
Take a De Morgan circuit of reuse depth one with `S` gates, `b` of them reused, deciding the
cubic MCSP slice on `N = 2 ^ m` bits. The expected number of bits left free by a restriction is
at most the cost of the shrunk output formula, a description of a small circuit and an allowance
for the cases where a reused gate still depends on the inputs.

Write `p = 2 ^ (-32)`, `a = 19 / 2 ^ 48`, `T = 2 S + 1`, `V = N * p ^ (r + s)` and
`D = computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`. For `32 < m`,
`t ≤ r` and `r + s ≤ m`, the budget is

`V ≤ p ^ r * a ^ s * T + 9 + D + 2 * V * p ^ t * (a ^ (r - t) * T + 8 * b)`.

At `m = 5859 u` for `u ≥ 1`, this gives `N ^ 15 ≤ S ^ 14` for circuits of reuse depth one
with up to `m ^ 2` reused gates, each read any number of times.

Cut at the reused gates. Each is now a fixed formula over the inputs alone. Together with the
output formula they have at most `2 S + 1` input leaves since every gate outside the cut is read
at most once. In the first `r` rounds of cslib-frontier's polynomial restriction we shrink the
reused gates' formulas for `r - t` rounds. Each leaf in a smallest formula for a remaining
function has chance `p ^ t` of surviving the last `t` rounds. When all reused gates become
constant, we plug their values into the output formula and shrink it for `s` fresh rounds.
Setting every free bit to zero gives an accepted table. Since at most `2 ^ D` tables pass,
the number of free bits exceeds the formula size by at most `D`, roughly the number of bits
needed to write down a circuit within the cubic cutoff. For prefixes that leave a reused gate
nonconstant we bound their share of the average by the second moment of the free count.

We use cslib-frontier's public one-round estimate, with factor `19 / 2 ^ 48` and additive
cost `4`. On paper, a sharper one-round estimate gives a larger exponent. We do not pursue that
here.

We need no cap on reads as in reuse mass or the hybrid's light mass, no cap of order `m` on
the number of reused gates as in guess and check or the hybrid's heavy set, and no cut-width
budget. Our exponent `15 / 14` is below the `13 / 12` of the reuse-mass, cut-width and hybrid
rungs. Reuse depth one and cut width one are incomparable. The chain of `AND(prev, prev)` gates
in `PNP.CutWidth.exists_circuit_cutWidth_one` has reused gates reading other reused gates (we
checked this by hand, not in Lean). Here the output alone has cut width `m ^ 2` in
`exists_circuit_beyond_earlier_caps`. That witness shares only constant gates, so it shows that
the hypotheses differ from the earlier caps, not that the bound reaches circuits the earlier
rungs miss.

The argument is ours. We sketched a two-stage restriction for reuse depth one on 2026-12-09;
that unverified sketch rested on a square-root shrinkage estimate. The argument here (2026-12-17)
instead shrinks each reused gate's formula and bounds the chance that one of its leaves survives,
and it pays for bad prefixes by the second moment. We checked the paper argument twice by hand
before writing the Lean statement. We know of no published statement of it, but we have not
checked priority. A circuit with `b` reused gates is a formula with `b` nondeterministic bits in
the sense of Klauck (2007, *One-way communication complexity and the Nečiporuk lower bound on
formula size*, SIAM J. Comput.).

Locality check by hand, outside Lean. Unit-cost oracle gates break the one-round shrinkage
estimate. The kill step uses it too, before it bounds the chance that a reused gate stays
nonconstant by `2 ^ (-32 t)` times the size of its shrunk formula. One bottom validity query in
the merge tree behind `PNP.Locality.not_MCSPHardLocal`, with its two reused header constants,
taken alone has reuse depth one. It accepts at most `2 ^ D` settings of the `K` table bits it
reads and accepts the zero completion. After one round it still depends on at least
`K * 2 ^ (-32) - D` free bits on average, far more for large `K` than the
`(19 / 2 ^ 48) * K + 4` shrinkage allows. The bound `2 S + 1` also assumes that each gate reads
at most two wires. Thus the argument does not prove the false `MCSPHardLocal`. Separately, the
whole tree nests reused gates and so fails the hypothesis `DepthOne`.

The `m ^ 2` target is the same `N ^ (13 / 12)` bound for circuits with up to `m ^ 2` reused gates
and no limit on how often each is read. NOT proved here is the `m ^ 2` target itself, even at
reuse depth one (there we prove only the exponent `15 / 14`), any bound for circuits where a
reused gate feeds another reused gate (reuse depth two or more, where the merge-tree oracle
circuits live), a stated size bound above `m ^ 2` reused gates at this arity schedule (the budget
has no cap on `b`, but we state the exponent `15 / 14` only up to `m ^ 2`), `MCSPHard`, any lower
bound for unrestricted circuits, or anything about whether P equals NP. The witness circuits
contain a formula for the same function, so they give no new lower bound for it.
-/

@[expose] public section

namespace PNP.ReuseDepth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString Filter
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth
open scoped BigOperators

/-- No reused gate reaches another by a path of one or more wires. A NOT in between does
not help. As in `readCount`, reads by dead gates count and can only make the class smaller.
Even `AND(g, g)` makes `g` reused. The output gate may be reused, in which case the cut
output is a constant. Constant gates have no arguments and satisfy the condition. -/
def DepthOne {n : ℕ} (c : Circuit signature n 1) : Prop :=
  ∀ g ∈ reusedGates c, ∀ i, cutSources c ((c.program.lines g).wires i) = ∅

instance {n : ℕ} (c : Circuit signature n 1) : Decidable (DepthOne c) :=
  inferInstanceAs (Decidable (∀ _ : Fin c.size, _))

/-- `r` rounds of cslib-frontier's polynomial restriction with `2 ^ 48` coefficients per round.
An entry stays free in a round when the first 32 hash bits are zero. -/
noncomputable def rounds {m r : ℕ} (hm : 32 < m) (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :
    PartialAssignment (Fin (2 ^ m)) :=
  polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)

section Cut

variable {n : ℕ}

/-- At reuse depth one the formula for a reused gate is independent of the guesses. -/
theorem expand_congr_of_depthOne {c : Circuit signature n 1} (hd : DepthOne c)
    (τ ν : reusedGates c → Bool) {g} (hg : g ∈ reusedGates c) :
    expand c (reusedGates c) τ g = expand c (reusedGates c) ν g := by
  exact expand_of_empty_sources c g (hd g hg) τ ν

/-- Each such formula computes the gate's true value on every input. -/
theorem expand_computes_of_depthOne {c : Circuit signature n 1} (hd : DepthOne c)
    (τ : reusedGates c → Bool) {g} (hg : g ∈ reusedGates c) (x : BitString n) :
    (expand c (reusedGates c) τ g).eval interpretation x =
      c.program.trace interpretation x (.gate g) := by
  rw [expand_congr_of_depthOne hd τ (fun j => c.program.trace interpretation x (.gate j)) hg,
    c.program.trace_gate]
  exact congrArg (interpretation _) (funext fun _ => cut_eval_trueGuess c (reusedGates c) x _)

/-- Changing the guesses preserves the number of input leaves in every set of addresses. -/
theorem cut_leafSizeIn_congr (c : Circuit signature n 1) (R : Finset (Fin c.size))
    (τ ν : R → Bool) (S : Finset (Fin n)) (w : Wire n c.size) :
    (cut c R τ w).leafSizeIn S = (cut c R ν w).leafSizeIn S := by
  induction w using c.program.wire_induction with
  | input i => simp only [cut.eq_1]
  | gate g ih =>
    by_cases h : g ∈ R
    · simp [cut_gate, h]
    · simp only [cut_gate, h, ↓reduceDIte, expand, Formula.leafSizeIn_gate]
      exact Finset.sum_congr rfl fun a _ => ih a

/-- Count each reused gate's formula once and include the cut output. -/
theorem pieces_leafSize_le (c : Circuit signature n 1) (τ : reusedGates c → Bool) :
    (∑ g : reusedGates c, (expand c (reusedGates c) τ g.val).leafSize) +
      (cut c (reusedGates c) τ (c.outputs 0)).leafSize ≤ 2 * c.size + 1 := by
  have hbranch := branch_leaves c (reusedGates c) τ (fun g hg => by
    have h : readCount c (.gate g) < 2 := by simpa [reusedGates] using hg
    rw [PNP.ReuseMass.reader_count]
    exact Nat.le_of_lt_succ h)
  simpa only [branch, Formula.leafSize_and, Formula.leafSize_andList, List.map_map,
    Finset.sum_map_toList, Function.comp_apply, checkGate_leaves] using hbranch

/-- If all reused gates are constant on the restricted inputs, we can substitute those
constants into the cut output, at any reuse depth. -/
theorem output_eq_cut_of_constant (c : Circuit signature n 1) {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) (ρ : PartialAssignment (Fin n))
    (τ : reusedGates c → Bool)
    (hτ : ∀ g : reusedGates c, ∀ x, c.program.trace interpretation (ρ.fill x) (.gate g.val) = τ g) :
    f ∘ ρ.fill = (cut c (reusedGates c) τ (c.outputs 0)).eval interpretation ∘ ρ.fill := by
  funext x
  rw [← funext (fun g => hτ g x), Function.comp_apply, Function.comp_apply, cut_eval_trueGuess]
  exact (congrFun (hc (ρ.fill x)) 0).symm

end Cut

section Restrictions

-- Compare the two constant completions to detect a free address without unfolding the rounds.
private theorem polynomialRestrictions_eq_none_iff {m d : ℕ} (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (i : Fin (2 ^ m)) :
    polynomialRestrictions hm b cs i = none ↔ ∀ c ∈ cs, polynomialRestriction hm c b i = none := by
  have free (ρ : PartialAssignment (Fin (2 ^ m))) :
      ρ i = none ↔ ρ.fill (fun _ => false) i ≠ ρ.fill (fun _ => true) i := by
    cases e : ρ i <;> simp [PartialAssignment.fill, e]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [free, List.forall_mem_cons]
    simp only [← ih]
    simp only [fill_polynomialRestrictions, List.foldr_cons]
    simp only [← fill_polynomialRestrictions]
    cases e : polynomialRestriction hm c b i <;> simp [e, ← free]

-- At a single address the polynomial hash gives a uniform word.
private theorem expect_keep_polynomial {m d : ℕ} (hm : m ≠ 0) (hd : 1 ≤ d) (b : Fin m)
    (i : Fin (2 ^ m)) :
    (𝔼 c : Fin d → BinaryField m,
      if polynomialRestriction hm c b i = none then (1 : ℚ≥0) else 0) =
        ((2 : ℚ≥0) ^ b.val)⁻¹ := by
  have h := (isKWiseIndependentHash_polynomialRestriction_words (d := d) hm).expect_prod
    (T := {i}) (by simpa using hd)
    (fun _ w => if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0)
  simpa only [Finset.prod_singleton, expect_decodeRestrictionWord_none] using! h

variable {m : ℕ} (hm : 32 < m)

/-- A prefix takes precedence over the remaining rounds. Only bits free in both stay free. -/
theorem rounds_append {r s : ℕ} (ks : Fin r → Fin (2 ^ 48) → BinaryField m)
    (ls : Fin s → Fin (2 ^ 48) → BinaryField m) :
    (rounds hm (Fin.append ks ls)).fill = (rounds hm ks).fill ∘ (rounds hm ls).fill ∧
    (rounds hm (Fin.append ks ls)).free = (rounds hm ks).free ∩ (rounds hm ls).free := by
  have eq (j : ℕ) : rounds (r := j) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq (r + s), eq r, eq s]
  exact restrictions_append hm ks ls

/-- Each address survives with probability `2 ^ (-32 r)`, whatever its weight. -/
theorem expect_sum_free (r : ℕ) (w : Fin (2 ^ m) → ℕ) :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m,
      ((∑ i ∈ (rounds hm ks).free, w i : ℕ) : ℚ≥0)) =
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ r * (∑ i, w i : ℕ) := by
  have eq : rounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact expect_free_weight hm r w

/-- Iterate the public one-round estimate. The additive costs sum to at most eight. -/
theorem shrink_rounds (s : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ks : Fin s → Fin (2 ^ 48) → BinaryField m,
      (formulaSize (f ∘ (rounds hm ks).fill) : ℚ≥0)) ≤
        (19 / 2 ^ 48 : ℚ≥0) ^ s * formulaSize f + 8 := by
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  have eq : rounds (r := s) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq, ← hsize, ← show F.eval interpretation = f from funext hF]
  exact PNP.ReuseMass.shrink_piece hm s F

open Classical in
/-- After `r - t` rounds take a minimum formula for each remaining function. For any of them
to stay nonconstant, at least one input leaf must survive the last `t` rounds. -/
theorem kill_rounds {r t : ℕ} (ht : t ≤ r) {ι : Type} [Fintype ι]
    (G : ι → Formula signature (2 ^ m)) :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m,
      if ∃ i x y, (G i).eval interpretation ((rounds hm ks).fill x) ≠
          (G i).eval interpretation ((rounds hm ks).fill y) then (1 : ℚ≥0) else 0) ≤
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ t *
        ((19 / 2 ^ 48 : ℚ≥0) ^ (r - t) * (∑ i, (G i).leafSize : ℕ) + 8 * Fintype.card ι) := by
  have eq : rounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact expect_nonconstant_le hm ht G

/-- Distinct addresses survive independently in pairs, so the variance of the free count
is at most its mean. -/
theorem expect_card_free_sq_le (r : ℕ) :
    (𝔼 ks : Fin r → Fin (2 ^ 48) → BinaryField m, ((rounds hm ks).free.card : ℚ≥0) ^ 2) ≤
      (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) ^ 2 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r := by
  have eq : rounds (r := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact expect_free_square_le hm r

/-- For a free count `F` of mean `μ`, charge bad prefixes twice the mean and cover the
excess by `(F - μ) ^ 2 / μ`. This costs at most one extra bit on average. -/
theorem bad_free_le (r : ℕ) (bad : (Fin r → Fin (2 ^ 48) → BinaryField m) → Prop)
    [DecidablePred bad] :
    (𝔼 ks, if bad ks then ((rounds hm ks).free.card : ℚ≥0) else 0) ≤
      2 * (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r) * (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) + 1 := by
  let F (ks : Fin r → Fin (2 ^ 48) → BinaryField m) := ((rounds hm ks).free.card : ℚ≥0)
  let μ := 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ r
  have mean : (𝔼 ks, F ks) = μ :=
    expect_card_free_polynomialRestrictions_eq (d := 2 ^ 48) (by omega : m ≠ 0)
      (by decide) ⟨32, hm⟩ r
  have second : (𝔼 ks, F ks ^ 2) ≤ μ ^ 2 + μ := expect_card_free_sq_le hm r
  -- Multiply through by μ and put the negative term on the left.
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

/-- The zero completion still meets the cubic cutoff. Counting accepted tables bounds
the number of free bits by the restricted formula size plus the description cost. -/
theorem card_free_le_description {r : ℕ} (hr : r ≤ m) (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :
    (rounds hm ks).free.card ≤ formulaSize (PNP.MoreReuse.M m ∘ (rounds hm ks).fill) +
      computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  refine card_free_le_formulaSize_add_description (polynomialRestrictionCutoff 16) m _
    (PartialAssignment.agrees_fill _ (fun _ => false)) ?_
  apply GapMCSP.slice_yesSet_eq_true_iff.mpr
  apply (complexity_polynomialRestrictions_fill_false_le (by omega) ⟨32, hm⟩ (List.ofFn ks)).trans
  simp only [List.length_ofFn, polynomialRestrictionCutoff]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) 1

end Restrictions

/-- **Reuse depth one budget.** Take `r` prefix rounds, the last `t` to make the reused gates
constant, then `s` fresh rounds for the output. The 32-bit prefix fits because `32 < m`, which
also gives `(2 ^ 16) ^ 2 ≤ N` for shrinkage. At most `m` rounds keep the zero completion within
the cubic cutoff. There is no cap on reused gates or their reads. Divide by
`2 ^ (32 * (r + s + t) + 48 * (s + (r - t)))` to recover the displayed budget above. -/
theorem depthOne_budget {m : ℕ} (hm : 32 < m) (r s t : ℕ) (ht : t ≤ r) (hrs : r + s ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m))) (hd : DepthOne c) :
    2 ^ (m + 32 * t + 48 * (s + (r - t))) ≤
      19 ^ s * 2 ^ (32 * (s + t) + 48 * (r - t)) * (2 * c.size + 1) +
      2 * 2 ^ m * 19 ^ (r - t) * 2 ^ (48 * s) * (2 * c.size + 1) +
      16 * 2 ^ m * 2 ^ (48 * (s + (r - t))) * (reusedGates c).card +
      (9 + computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) *
        2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) := by
  classical
  let p := ((2 : ℚ≥0) ^ 32)⁻¹
  let a := (19 / 2 ^ 48 : ℚ≥0)
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  let T := 2 * c.size + 1
  -- With all guesses false we can fix both the gate formulas and the output leaf positions.
  let τ : reusedGates c → Bool := fun _ => false
  let G := fun g : reusedGates c => expand c (reusedGates c) τ g.val
  let Y := cut c (reusedGates c) τ (c.outputs 0)
  let bad (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :=
    ∃ i x y, (G i).eval interpretation ((rounds hm ks).fill x) ≠
      (G i).eval interpretation ((rounds hm ks).fill y)
  let live {j : ℕ} (ks : Fin j → Fin (2 ^ 48) → BinaryField m) :=
    ((rounds hm ks).free.card : ℚ≥0)
  let leaves (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :=
    (Y.leafSizeIn (rounds hm ks).free : ℚ≥0)
  -- Estimate the average over the fresh rounds with the prefix fixed.
  have per (ks : Fin r → Fin (2 ^ 48) → BinaryField m) :
      (𝔼 ls : Fin s → Fin (2 ^ 48) → BinaryField m, live (Fin.append ks ls)) ≤
        a ^ s * leaves ks + 8 + D + p ^ s * (if bad ks then live ks else 0) := by
    by_cases h : bad ks
    · -- Charge every surviving bit when some gate is still nonconstant.
      rw [ite_eq_left h]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have hfree (ls : Fin s → Fin (2 ^ 48) → BinaryField m) :=
        (rounds_append hm ks ls).2
      simp only [live, hfree]
      simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id,
        Finset.univ_inter, Finset.inter_comm] using
          (expect_sum_free hm s (fun i => if i ∈ (rounds hm ks).free then 1 else 0)).le
    -- Otherwise read each constant from the zero completion and shrink the cut output.
    rw [ite_eq_right h, mul_zero, add_zero]
    let f := PNP.MoreReuse.M m ∘ (rounds hm ks).fill
    let ν := fun i : reusedGates c =>
      (G i).eval interpretation ((rounds hm ks).fill (fun _ => false))
    have hν : f = (cut c (reusedGates c) ν (c.outputs 0)).eval interpretation ∘
        (rounds hm ks).fill := by
      apply output_eq_cut_of_constant c hc
      intro g x
      rw [← expand_computes_of_depthOne hd τ g.property]
      exact of_not_not fun ne => h ⟨g, x, fun _ => false, ne⟩
    have hf : (formulaSize f : ℚ≥0) ≤ leaves ks := by
      rw [hν]
      unfold leaves Y
      rw [cut_leafSizeIn_congr c _ τ ν]
      exact Nat.cast_le.mpr (formulaSize_comp_fill_le_leafSizeIn (fun _ => rfl) _)
    have cost (ls : Fin s → Fin (2 ^ 48) → BinaryField m) :
        live (Fin.append ks ls) ≤ (formulaSize (f ∘ (rounds hm ls).fill) : ℚ≥0) + D := by
      have hcost := card_free_le_description hm hrs (Fin.append ks ls)
      rw [(rounds_append hm ks ls).1, ← Function.comp_assoc] at hcost
      exact (Nat.cast_le.mpr hcost).trans_eq (Nat.cast_add _ _)
    refine (Finset.expect_le_expect fun ls _ => cost ls).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    exact add_le_add_left ((shrink_rounds hm s f).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hf (by positivity)) _)) _
  -- Use the same leaf budget for the output and for all the reused gates together.
  have pieces : (∑ i, (G i).leafSize) + Y.leafSize ≤ T := pieces_leafSize_le c τ
  have out : (𝔼 ks, leaves ks) ≤ p ^ r * T := by
    have h := expect_sum_free hm r (fun i => Y.leafSizeIn {i})
    simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ] at h
    exact h.trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans pieces)) (by positivity))
  have failed : (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) ≤
      p ^ t * (a ^ (r - t) * T + 8 * (reusedGates c).card) := by
    have h := kill_rounds hm ht G
    rw [Fintype.card_coe] at h
    refine h.trans ?_
    have hG := (Nat.le_add_right _ _).trans pieces
    gcongr
  have hp : p ^ s ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by norm_num))
  -- Split the full average into the prefix and the independent final rounds.
  have budget : (2 : ℚ≥0) ^ m * p ^ (r + s) ≤ p ^ r * a ^ s * T + 9 + D +
      2 * (2 ^ m * p ^ (r + s)) * p ^ t * (a ^ (r - t) * T + 8 * (reusedGates c).card) := by
    have mean : (𝔼 ks : Fin (r + s) → Fin (2 ^ 48) → BinaryField m, live ks) =
        2 ^ m * p ^ (r + s) :=
      expect_card_free_polynomialRestrictions_eq (d := 2 ^ 48) (by omega : m ≠ 0)
        (by decide) ⟨32, hm⟩ (r + s)
    refine mean.ge.trans ?_
    rw [← Fintype.expect_equiv (Fin.appendEquiv r s)
      (fun x => live (Fin.append x.1 x.2)) _ (fun _ => rfl), Fintype.expect_prod_type]
    refine (Finset.expect_le_expect fun ks _ => per ks).trans ?_
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
    have loss := (bad_free_le hm r bad).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left failed (by positivity)) 1)
    refine (add_le_add (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left out (by positivity)) _) _)
        (mul_le_mul_of_nonneg_left loss (by positivity))).trans ?_
    change a ^ s * (p ^ r * T) + 8 + D + p ^ s * (2 * (2 ^ m * p ^ r) *
      (p ^ t * (a ^ (r - t) * T + 8 * (reusedGates c).card)) + 1) ≤ _
    rw [mul_add (p ^ s), mul_one, pow_add]
    refine (add_le_add_right (add_le_add_right hp _) _).trans_eq ?_
    ring
  -- Clear denominators before passing back to natural numbers.
  have bound : (2 : ℚ≥0) ^ (m + 32 * t + 48 * (s + (r - t))) ≤
      19 ^ s * 2 ^ (32 * (s + t) + 48 * (r - t)) * T +
      2 * 2 ^ m * 19 ^ (r - t) * 2 ^ (48 * s) * T +
      16 * 2 ^ m * 2 ^ (48 * (s + (r - t))) * (reusedGates c).card +
      (9 + D) * 2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) := by
    have h := mul_le_mul_of_nonneg_right budget
      (show (0 : ℚ≥0) ≤ 2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) by positivity)
    simp only [p, a, Nat.mul_add, pow_add, pow_mul, div_pow, inv_pow] at h ⊢
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_) <;> field_simp
    ring
  exact_mod_cast bound

/-- At `m = 5859 u`, the budget with `144 u` prefix rounds, `36 u` output rounds and
`t = u` forces the size bound when at most `m ^ 2` gates are reused. -/
theorem pow_fifteen_of_budget (u S b : ℕ) (hu : 1 ≤ u) (hb : b ≤ (5859 * u) ^ 2)
    (h : 2 ^ (5859 * u + 32 * u + 48 * (36 * u + (144 * u - u))) ≤
      19 ^ (36 * u) * 2 ^ (32 * (36 * u + u) + 48 * (144 * u - u)) * (2 * S + 1) +
      2 * 2 ^ (5859 * u) * 19 ^ (144 * u - u) * 2 ^ (48 * (36 * u)) * (2 * S + 1) +
      16 * 2 ^ (5859 * u) * 2 ^ (48 * (36 * u + (144 * u - u))) * b +
      (9 + computableFunctionsLogBound (5859 * u) (polynomialRestrictionCutoff 16 (5859 * u))) *
        2 ^ (32 * (144 * u + 36 * u + u) + 48 * (36 * u + (144 * u - u)))) :
    (2 ^ (5859 * u) : ℕ) ^ 15 ≤ S ^ 14 := by
  exact pow_fifteen_of_depth_budget u S b hu hb h

/-- **Reuse depth one.** At `m = 5859 u` for positive `u`, any De Morgan circuit of reuse depth
one deciding the cubic MCSP slice on `N = 2 ^ m` bits with at most `m ^ 2` reused gates, each
read any number of times, has `S` gates with `N ^ 15 ≤ S ^ 14`. -/
theorem pow_fifteen_depthOne (u : ℕ) (hu : 1 ≤ u)
    (c : Circuit signature (2 ^ (5859 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (5859 * u))))
    (hd : DepthOne c) (hb : (reusedGates c).card ≤ (5859 * u) ^ 2) :
    (2 ^ (5859 * u) : ℕ) ^ 15 ≤ c.size ^ 14 := by
  exact pow_fifteen_of_budget u c.size _ hu hb
    (depthOne_budget (by omega) (144 * u) (36 * u) u (by omega) (by omega) c hc hd)

/-- The same bound for infinitely many arities. -/
theorem frequently_pow_fifteen_depthOne :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M m)) → DepthOne c →
        (reusedGates c).card ≤ m ^ 2 → (2 ^ m : ℕ) ^ 15 ≤ c.size ^ 14 := by
  apply frequently_atTop.2
  intro n
  exact ⟨5859 * (n + 1), by omega, pow_fifteen_depthOne (n + 1) (by omega)⟩

/-- The circuit of a formula reuses no gate, so it has reuse depth one. -/
theorem depthOne_toCircuit {n : ℕ} (F : Formula signature n) : DepthOne F.toCircuit := by
  simp [DepthOne, reusedGates_toCircuit]

/-- A formula circuit meets both hypotheses at every arity in the schedule. -/
theorem exists_circuit_meets_depthOne_caps (u : ℕ) (hu : 1 ≤ u) :
    ∃ c : Circuit signature (2 ^ (5859 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (5859 * u))) ∧ DepthOne c ∧
        (reusedGates c).card ≤ (5859 * u) ^ 2 := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (PNP.MoreReuse.M (5859 * u))
  refine ⟨F.toCircuit, hF.toCircuit, depthOne_toCircuit F, ?_⟩
  rw [reusedGates_toCircuit, Finset.card_empty]
  exact (show 0 < (5859 * u) ^ 2 by positivity).le

/-- Start with a formula for the slice and append `m ^ 2` true gates. AND each into the
output `N` times. Only constants are shared, so duplicating each at every read removes all
reuse at a cost of at most `2 S + 1` extra gates. This only shows that our hypotheses allow
circuits the caps of every earlier rung reject. The circuit contains a formula for the same
function, so it gives no new lower bound for that function. -/
theorem exists_circuit_beyond_earlier_caps (u : ℕ) (hu : 1 ≤ u) :
    ∃ c : Circuit signature (2 ^ (5859 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (5859 * u))) ∧ DepthOne c ∧
        (reusedGates c).card = (5859 * u) ^ 2 ∧
        (∀ g ∈ reusedGates c, 2 ^ (5859 * u) ≤ readCount c (.gate g)) ∧
        5859 * u < 3 * (reusedGates c).card ∧
        2 ^ (300 * (5859 * u / 396) - 7) <
          (reusedGates c).card + PNP.ReuseMass.reusedFanOut c ∧
        (∀ k, CutWidthLE c k → (5859 * u) ^ 2 ≤ k) ∧
        (∀ H ⊆ reusedGates c, 6 * H.card ≤ 5859 * u →
          2 ^ (86 * (5859 * u / 564)) < 128 * PNP.ReuseMass.lightMass c H) := by
  exact exists_chain_beyond_caps (5859 * u) (by omega) (PNP.MoreReuse.M (5859 * u))

end PNP.ReuseDepth
