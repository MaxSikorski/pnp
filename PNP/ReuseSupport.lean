/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import PNP.ReuseMass
public import CslibFrontier.Computability.Circuit.Support
import PNP.ReuseDepth.TrueChain
import PNP.ReuseSupport.Kill
import PNP.ReuseSupport.Prefix
import PNP.ReuseSupport.Arithmetic
import CslibFrontier.Computability.MCSP.PolynomialRestriction
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Reuse support at the cubic MCSP cutoff

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?), we measure reuse by the set `U` of table positions that some reused gate can read,
directly or through other gates. We call this set the reuse support. It is structural. A wire
from a position counts even if changing that bit never changes the gate's value.

Take a De Morgan circuit with `S` gates deciding the cubic MCSP slice on `N = 2 ^ m` bits.
We bound the expected number of free bits by twice the combined cost of shrinking the
output formula and describing a small circuit. Write `p = 2 ^ (-32)`, `a = 19 / 2 ^ 48`,
`T = 2 S + 1`, `V = N * p ^ (q + r)` and
`D = computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`.
For `32 < m`, `q + r ≤ m`, `32 q ≤ m` and `4 |U| ≤ 2 ^ (32 q)`, the budget is

`V ≤ 2 * p ^ q * a ^ r * T + 2 * (8 + D)`.

At `m = 396 u`, `u ≥ 2`, take `r = 3 u` and `q = 9 u - 6`. If the reused gates together read
at most `2 ^ (288 u - 194)` table positions, we get `N ^ 13 ≤ S ^ 12`. There is no cap on the
number of reused gates, their reads, how deeply they nest or the cut width. The support cap
is `N ^ ((288 - 194 / u) / 396)`. This is about `N ^ 0.48` at `u = 2`, and the exponent tends
to that of `N ^ (8 / 11)`.

In the first `q` rounds of cslib-frontier's polynomial restriction, the chance that some
position in `U` stays free is at most `|U| * p ^ q ≤ 1 / 4`. Otherwise every reused gate is
constant on the restricted cube. Plugging these constants into the cut formula gives the
output. Every gate outside the reused set is read at most once, so the cut output has at most
`2 S + 1` input leaves. Their positions do not depend on the constants. At most `p ^ q * T`
leaves survive on average over all first stages. For each good first stage we shrink the
restricted formula for `r` fresh rounds at the public rate. The zero completion passes, and
at most `2 ^ D` tables pass. So the free count exceeds the formula size by at most `D`, roughly
the number of bits needed to write down a circuit within the cubic cutoff. We charge bad first
stages their whole free count. By pairwise independence they carry at most half the mean.

We use cslib-frontier's public one-round estimate with `2 ^ 48` coefficients, factor
`19 / 2 ^ 48` and additive cost `4` (at most `8` over any number of rounds). We take the union
of the gate supports from its
`Circuit/Support.lean` (`Program.gateSupport`). A gate's value depends only on its support
(`Program.eval_congr`, the gate case of `Program.trace_congr`).

Compared by hand, outside Lean: this is the first of our rungs that allows reused gates
feeding reused gates without also limiting their number, their reads or the cut width.
The support cap and the earlier caps are incomparable. One reused gate reading every table
position breaks this cap.
Many reused gates, read many times and nested deeply, fit it if together they read few
positions. The exponent `13 / 12` matches reuse mass, cut width and the hybrid, and exceeds
the `15 / 14` that `PNP.ReuseDepth` proves at reuse depth one. Both witnesses below have reuse
depth one. This file gives no Lean witness with nested reused gates and small nonempty support.

Locality check by hand, outside Lean. Unit-cost oracle gates break the one-round estimate
used for the `r` fresh rounds. A parity oracle on `t` inputs keeps about `t * 2 ^ (-32)`
essential inputs on average, more than `(19 / 2 ^ 48) * t + 4` for large `t`. So the argument
does not prove the false `PNP.Locality.MCSPHardLocal`. Separately, at the cubic cutoff and the
arities above, the merge-tree circuits behind `PNP.Locality.not_MCSPHardLocal` have at least two
merge levels (six at `u = 2`, more for larger `u`; our arithmetic, not checked in Lean). So every
leaf gate is read by all the gates of its parent node, and these reused leaf gates together read
every table position, so those circuits fail the support hypothesis.

The argument is ours (2026-12-17). We checked the paper argument by hand before writing the
Lean statement. We know of no published statement of it, but we have not checked priority. As
in `PNP.ReuseDepth`, a circuit with `b` reused gates is a formula with `b` nondeterministic bits
in the sense of Klauck (2007).

NOT proved here is any bound when the reused gates together read more than
`2 ^ (288 u - 194)` table positions (the merge-tree oracle circuits, and most circuits, read
every position), the exponent `13 / 12` at arities other than `m = 396 u`, the `m ^ 2` target
(the same `N ^ (13 / 12)` bound for circuits with up to `m ^ 2` reused gates and no limit on
how often each is read), `MCSPHard`, any lower bound for unrestricted circuits, or anything
about whether P equals NP. The witness circuits contain a formula for the same function,
so they give no new lower bound for it.
-/

@[expose] public section

namespace PNP.ReuseSupport

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP PNP.LimitedReuse
open scoped BigOperators

/-- Table positions that some reused gate can read, directly or through other gates.
The support is structural: a wire from a position counts even if the gate's value ignores it.
As in `readCount`, reads by dead gates count, so a gate read twice only by dead gates is reused;
this can only make the support larger and the hypothesis stricter. Constant gates read no
position. -/
def reuseSupport {n : ℕ} (c : Circuit signature n 1) : Finset (Fin n) :=
  (reusedGates c).biUnion c.program.gateSupport

/-- When every position in the reuse support is fixed, every completion gives the same
value at each reused gate, even when one reused gate feeds another. -/
theorem trace_reused_eq_of_disjoint {n : ℕ} (c : Circuit signature n 1)
    (ρ : BitString.PartialAssignment (Fin n)) (h : Disjoint (reuseSupport c) ρ.free)
    {g : Fin c.size} (hg : g ∈ reusedGates c) (x y : BitString n) :
    c.program.trace interpretation (ρ.fill x) (.gate g) =
      c.program.trace interpretation (ρ.fill y) (.gate g) := by
  apply c.program.trace_congr
  intro i hi
  have hiU : i ∈ reuseSupport c := Finset.mem_biUnion.mpr ⟨g, hg, hi⟩
  have hnf : i ∉ ρ.free := Finset.disjoint_left.mp h hiU
  rw [BitString.PartialAssignment.mem_free] at hnf
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hnf
  simp [BitString.PartialAssignment.fill, hb]

/-- The chance that some position of `U` stays free is at most the expected number
of such positions. -/
theorem expect_failure_le {m : ℕ} (hm : 32 < m) (q : ℕ) (U : Finset (Fin (2 ^ m))) :
    (𝔼 ks : Fin q → Fin (2 ^ 48) → BinaryField m,
      if Disjoint U (PNP.ReuseDepth.rounds hm ks).free then (0 : ℚ≥0) else 1) ≤
      U.card * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q := by
  have h := PNP.ReuseDepth.expect_sum_free hm q (fun i => if i ∈ U then 1 else 0)
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id, Finset.univ_inter] at h
  rw [mul_comm, ← h]
  apply Finset.expect_le_expect
  intro ks _
  split
  · positivity
  · rename_i hbad
    obtain ⟨i, hi, hfree⟩ := Finset.not_disjoint_iff.mp hbad
    exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hfree, hi⟩⟩

/-- On a good first stage, read the constants at the zero completion. The input leaves
at free positions are the same for these constants as for the all-false guess. -/
theorem formulaSize_le_of_disjoint {m : ℕ} (hm : 32 < m) {q : ℕ}
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (ks : Fin q → Fin (2 ^ 48) → BinaryField m)
    (h : Disjoint (reuseSupport c) (PNP.ReuseDepth.rounds hm ks).free) :
    formulaSize (PNP.MoreReuse.M m ∘ (PNP.ReuseDepth.rounds hm ks).fill) ≤
      (GuessCheck.cut c (reusedGates c) (fun _ => false) (c.outputs 0)).leafSizeIn
        (PNP.ReuseDepth.rounds hm ks).free := by
  let ρ := PNP.ReuseDepth.rounds hm ks
  let ν : reusedGates c → Bool := fun g =>
    c.program.trace interpretation (ρ.fill (fun _ => false)) (.gate g.val)
  have hν := PNP.ReuseDepth.output_eq_cut_of_constant c hc ρ ν
    (fun g x => trace_reused_eq_of_disjoint c ρ h g.property x _)
  rw [hν, PNP.ReuseDepth.cut_leafSizeIn_congr c _ (fun _ => false) ν]
  exact formulaSize_comp_fill_le_leafSizeIn (fun _ => rfl) _

/-- Fix the first `q` rounds. If they fix the reuse support, shrink the restricted output
for `r` fresh rounds and count the accepted tables. Otherwise charge every surviving bit. -/
theorem expect_after_prefix_le {m : ℕ} (hm : 32 < m) (q r : ℕ) (hr : q + r ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (ks : Fin q → Fin (2 ^ 48) → BinaryField m) :
    (𝔼 ls : Fin r → Fin (2 ^ 48) → BinaryField m,
      ((PNP.ReuseDepth.rounds hm (Fin.append ks ls)).free.card : ℚ≥0)) ≤
      (19 / 2 ^ 48 : ℚ≥0) ^ r *
          (GuessCheck.cut c (reusedGates c) (fun _ => false) (c.outputs 0)).leafSizeIn
            (PNP.ReuseDepth.rounds hm ks).free + 8 +
        computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) +
        ((2 : ℚ≥0) ^ 32)⁻¹ ^ r *
          (if Disjoint (reuseSupport c) (PNP.ReuseDepth.rounds hm ks).free then 0
            else ((PNP.ReuseDepth.rounds hm ks).free.card : ℚ≥0)) := by
  exact expect_after_prefix_of_good hm q r hr (reuseSupport c) _ ks
    (formulaSize_le_of_disjoint hm c hc ks)

/-- Bound the free count on bad first stages, averaged over all first stages. Count pairs
of free positions with the first in `U`, allowing one extra copy of its survival chance
for the diagonal. -/
theorem expect_bad_free_le {m : ℕ} (hm : 32 < m) (q : ℕ) (U : Finset (Fin (2 ^ m))) :
    (𝔼 ks : Fin q → Fin (2 ^ 48) → BinaryField m,
      if Disjoint U (PNP.ReuseDepth.rounds hm ks).free then (0 : ℚ≥0)
        else ((PNP.ReuseDepth.rounds hm ks).free.card : ℚ≥0)) ≤
      U.card * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q * (1 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q) := by
  exact expect_bad_free_pairs_le hm q U

/-- If the expected number of free positions in `U` is at most a quarter and the total
mean is at least one, bad first stages carry at most half the total mean. -/
theorem expect_bad_free_le_half {m : ℕ} (hm : 32 < m) (q : ℕ) (hq : 32 * q ≤ m)
    (U : Finset (Fin (2 ^ m))) (hU : 4 * U.card ≤ 2 ^ (32 * q)) :
    (𝔼 ks : Fin q → Fin (2 ^ 48) → BinaryField m,
      if Disjoint U (PNP.ReuseDepth.rounds hm ks).free then (0 : ℚ≥0)
        else ((PNP.ReuseDepth.rounds hm ks).free.card : ℚ≥0)) ≤
      2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q / 2 := by
  refine (expect_bad_free_le hm q U).trans ?_
  rw [inv_pow, ← pow_mul]
  have hsmall : (U.card : ℚ≥0) * (2 ^ (32 * q))⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hU
  have hmean : (1 : ℚ≥0) ≤ 2 ^ m * (2 ^ (32 * q))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hq
  refine (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hmean _) (by positivity)).trans_eq (by ring)

/-- **Reuse support budget.** The 32-bit prefix fits because `32 < m`, which also gives
`(2 ^ 16) ^ 2 ≤ N` for shrinkage. At most `m` rounds keep the zero completion within the cubic
cutoff. The condition `32 q ≤ m` gives `μ = N * p ^ q ≥ 1`, and the support cap gives
`|U| * p ^ q ≤ 1 / 4`. Thus the bad stages cost at most `p ^ r * μ / 2 = V / 2`. Divide by
`2 ^ (32 q + 48 r)` to recover the budget above. -/
theorem reuseSupport_budget (m q r : ℕ) (hm : 32 < m)
    (hr : q + r ≤ m) (hq : 32 * q ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (hu : 4 * (reuseSupport c).card ≤ 2 ^ (32 * q)) :
    2 ^ (m + 16 * r) ≤
      2 * 19 ^ r * (2 * c.size + 1) +
      2 * (8 + computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) *
        2 ^ (32 * q + 48 * r) := by
  let p := ((2 : ℚ≥0) ^ 32)⁻¹
  let a := (19 / 2 ^ 48 : ℚ≥0)
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  let T := 2 * c.size + 1
  let Y := GuessCheck.cut c (reusedGates c) (fun _ => false) (c.outputs 0)
  let live {j : ℕ} (ks : Fin j → Fin (2 ^ 48) → BinaryField m) :=
    ((PNP.ReuseDepth.rounds hm ks).free.card : ℚ≥0)
  -- Count the free input leaves with the same guess at every prefix.
  have out : (𝔼 ks : Fin q → Fin (2 ^ 48) → BinaryField m,
      (Y.leafSizeIn (PNP.ReuseDepth.rounds hm ks).free : ℚ≥0)) ≤ p ^ q * T := by
    have h := PNP.ReuseDepth.expect_sum_free hm q (fun i => Y.leafSizeIn {i})
    simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ] at h
    have pieces := PNP.ReuseDepth.pieces_leafSize_le c (fun _ => false)
    exact h.trans_le (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans pieces)) (by positivity))
  have half := expect_bad_free_le_half hm q hq (reuseSupport c) hu
  have mean : (𝔼 ks : Fin (q + r) → Fin (2 ^ 48) → BinaryField m, live ks) =
      2 ^ m * p ^ (q + r) := by
    have h := PNP.ReuseDepth.expect_sum_free hm (q + r) (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] at h
    rw [h, mul_comm]
  -- Split the seeds and average the bound for each fixed prefix.
  have budget : (2 : ℚ≥0) ^ m * p ^ (q + r) ≤
      a ^ r * (p ^ q * T) + 8 + D + p ^ r * (2 ^ m * p ^ q / 2) := by
    rw [← mean, ← Fintype.expect_equiv (Fin.appendEquiv q r)
      (fun x => live (Fin.append x.1 x.2)) _ (fun _ => rfl), Fintype.expect_prod_type]
    refine (Finset.expect_le_expect fun ks _ => expect_after_prefix_le hm q r hr c hc ks).trans ?_
    simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
    gcongr
  -- Absorb half the mean and clear the denominators.
  have bound : (2 : ℚ≥0) ^ (m + 16 * r) ≤
      2 * 19 ^ r * T + 2 * (8 + D) * 2 ^ (32 * q + 48 * r) := by
    have hX : (2 : ℚ≥0) ^ m * p ^ (q + r) / 2 ≤ a ^ r * (p ^ q * T) + 8 + D := by
      have e : p ^ r * (2 ^ m * p ^ q / 2) = (2 : ℚ≥0) ^ m * p ^ (q + r) / 2 := by ring
      rw [e] at budget
      refine le_of_add_le_add_right (a := (2 : ℚ≥0) ^ m * p ^ (q + r) / 2) ?_
      rw [add_halves]
      exact budget
    have h := mul_le_mul_of_nonneg_right hX
      (show (0 : ℚ≥0) ≤ 2 * 2 ^ (32 * q + 48 * r) by positivity)
    simp only [p, a, pow_add, pow_mul, div_pow, inv_pow] at h ⊢
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · field_simp
      rw [← mul_pow]
      norm_num
    · field_simp
      ring
  exact_mod_cast bound

/-- At the chosen schedule, dividing by `2 ^ (444 u)` bounds the two costs together
strictly below one if `S < 2 ^ (429 u)`. The estimate holds uniformly for `u ≥ 2`. -/
theorem pow_thirteen_of_support_budget (u S : ℕ) (hu : 2 ≤ u)
    (h : 2 ^ (396 * u + 16 * (3 * u)) ≤
      2 * 19 ^ (3 * u) * (2 * S + 1) +
      2 * (8 + computableFunctionsLogBound (396 * u) (polynomialRestrictionCutoff 16 (396 * u))) *
        2 ^ (32 * (9 * u - 6) + 48 * (3 * u))) :
    (2 ^ (396 * u) : ℕ) ^ 13 ≤ S ^ 12 := by
  exact pow_thirteen_of_schedule u S hu h

/-- **Reuse support.** At `m = 396 u` with `u ≥ 2`, take `r = 3 u` and `q = 9 u - 6`. The
support cap `2 ^ (288 u - 194) = N ^ ((288 - 194 / u) / 396)` suffices for `N ^ 13 ≤ S ^ 12`
without any limit on the number of reused gates, their reads, their nesting or the cut width. -/
theorem pow_thirteen_of_reuseSupport (u : ℕ) (hu : 2 ≤ u)
    (c : Circuit signature (2 ^ (396 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (396 * u))))
    (hU : (reuseSupport c).card ≤ 2 ^ (288 * u - 194)) :
    (2 ^ (396 * u) : ℕ) ^ 13 ≤ c.size ^ 12 := by
  have h4 : 4 * (reuseSupport c).card ≤ 2 ^ (32 * (9 * u - 6)) := by
    have : 2 ^ (32 * (9 * u - 6)) = 4 * 2 ^ (288 * u - 194) := by
      rw [show 32 * (9 * u - 6) = 2 + (288 * u - 194) by omega, pow_add]
      norm_num
    omega
  exact pow_thirteen_of_support_budget u c.size hu
    (reuseSupport_budget (396 * u) (9 * u - 6) (3 * u) (by omega) (by omega) (by omega) c hc h4)

/-- The circuit of a formula reuses no gate, so its reuse support is empty. -/
theorem reuseSupport_toCircuit {n : ℕ} (F : Formula signature n) :
    reuseSupport F.toCircuit = ∅ := by
  simp [reuseSupport, reusedGates_toCircuit]

/-- Constant gates read no position, so shared constants add nothing to the reuse support. -/
theorem reuseSupport_eq_empty_of_const {n : ℕ} (c : Circuit signature n 1)
    (h : ∀ g ∈ reusedGates c, ∃ b, (c.program.lines g).op = Boolean.Op.const b) :
    reuseSupport c = ∅ := by
  rw [reuseSupport, Finset.eq_empty_iff_forall_notMem]
  simp only [Finset.mem_biUnion, not_exists, not_and]
  intro i g hg hi
  obtain ⟨b, hb⟩ := h g hg
  change i ∈ c.program.trace (supportInterpretation _ _) (fun i => {i}) (.gate g) at hi
  rw [Program.trace_gate] at hi
  simp [supportInterpretation, hb] at hi

/-- A formula for the slice meets the support cap at every arity in the schedule. -/
theorem exists_circuit_meets_support_cap (u : ℕ) (hu : 2 ≤ u) :
    ∃ c : Circuit signature (2 ^ (396 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (396 * u))) ∧
        PNP.ReuseDepth.DepthOne c ∧
        (reuseSupport c).card ≤ 2 ^ (288 * u - 194) := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (PNP.MoreReuse.M (396 * u))
  refine ⟨F.toCircuit, hF.toCircuit, PNP.ReuseDepth.depthOne_toCircuit F, ?_⟩
  rw [reuseSupport_toCircuit, Finset.card_empty]
  exact (Nat.zero_le 2).trans (Nat.le_self_pow (by omega) _)

/-- Share `m ^ 2` true gates and read each at least `N` times. Only constants are shared,
so this circuit also has reuse depth one. It shows only that the support cap allows circuits
the earlier count-based caps reject. It contains a formula for the same function, so it gives
no new lower bound for that function. -/
theorem exists_circuit_beyond_earlier_caps_support (u : ℕ) (hu : 2 ≤ u) :
    ∃ c : Circuit signature (2 ^ (396 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (396 * u))) ∧
        PNP.ReuseDepth.DepthOne c ∧
        reuseSupport c = ∅ ∧
        (reusedGates c).card = (396 * u) ^ 2 ∧
        (∀ g ∈ reusedGates c, 2 ^ (396 * u) ≤ readCount c (.gate g)) ∧
        396 * u < 3 * (reusedGates c).card ∧
        2 ^ (300 * (396 * u / 396) - 7) <
          (reusedGates c).card + PNP.ReuseMass.reusedFanOut c ∧
        (∀ k, PNP.CutWidth.CutWidthLE c k → (396 * u) ^ 2 ≤ k) ∧
        (∀ H ⊆ reusedGates c, 6 * H.card ≤ 396 * u →
          2 ^ (86 * (396 * u / 564)) < 128 * PNP.ReuseMass.lightMass c H) := by
  have hm : 1 ≤ 396 * u := by omega
  generalize 396 * u = m at hm ⊢
  have hN : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) _
  obtain ⟨c, hc, hcard, hv, hr⟩ :=
    PNP.ReuseDepth.exists_true_chain (PNP.MoreReuse.M m) (2 ^ m) (m ^ 2) hN
  have hsq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨c, hc, ?_, ?_, hcard, hr, by omega, ?_, ?_, ?_⟩
  · intro g hg i
    have h := Nat.zero_lt_of_lt i.isLt
    rw [(hv g hg).1] at h
    exact (Nat.not_lt_zero _ h).elim
  · exact reuseSupport_eq_empty_of_const c fun g hg => ⟨true, (hv g hg).1⟩
  · obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < (reusedGates c).card by omega)
    have hfan : readCount c (.gate g) ≤ PNP.ReuseMass.reusedFanOut c :=
      Finset.single_le_sum (f := fun j => readCount c (.gate j)) (fun _ _ => Nat.zero_le _) hg
    have hread := hr g hg
    have hpow : (2 : ℕ) ^ (300 * (m / 396) - 7) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro k hk
    rw [← hcard]
    exact (Finset.card_le_card (fun g hg => (hv g hg).2)).trans hk.1
  · intro H _ hH
    obtain ⟨g, hg⟩ := Finset.sdiff_nonempty_of_card_lt_card
      (show H.card < (reusedGates c).card by omega)
    have hlight : 1 + readCount c (.gate g) ≤ PNP.ReuseMass.lightMass c H :=
      Finset.single_le_sum (f := fun j => 1 + readCount c (.gate j))
        (fun _ _ => Nat.zero_le _) hg
    have hread := hr g (Finset.mem_sdiff.mp hg).1
    have hpow : (2 : ℕ) ^ (86 * (m / 564)) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

end PNP.ReuseSupport
