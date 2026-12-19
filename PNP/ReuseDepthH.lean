/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import PNP.ReuseLadder
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import CslibFrontier.Foundations.Data.Finset.Expect
import all PNP.CutWidth
import PNP.ReuseDepth.Survival
import PNP.ReuseDepth.Moments
import PNP.ReuseDepth.Kill
import PNP.ReuseDepth.TrueChain
import PNP.MoreReuse.LineReads
import Mathlib.Algebra.Order.BigOperators.Expect
import PNP.ReuseDepthH.Kill
import PNP.ReuseDepthH.Prefix
import PNP.ReuseDepthH.Output
import PNP.ReuseDepthH.Arithmetic
import PNP.ReuseDepthH.Witness

/-!
# Reuse depth h at the cubic MCSP cutoff

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?), we say a circuit has reuse depth at most `h` if we can put its reused gates in
layers `0, …, h - 1` as follows. Walk back from each input of a reused gate through unshared
gates. The first reused gates we meet (`PNP.CutWidth.cutSources`) must all be in smaller layers.
Depth zero means no reused gates (`reuseDepthLE_zero_iff`), depth one is
`PNP.ReuseDepth.DepthOne` (`reuseDepthLE_one_iff`), and increasing `h` keeps every circuit
already in the class (`reuseDepthLE_succ`).

We ignore the labels of gates read at most once. Reads by dead gates count, as do both slots
of `AND(g, g)`. A reused output gate still has to meet the condition on its inputs.

Take a De Morgan circuit of reuse depth at most `h` deciding the cubic MCSP slice on
`N = 2 ^ m` bits. It has `S` gates, `b` of them reused. Layer `i` gets `r_i` restriction rounds,
the last `t_i` to make its gates constant. The output gets `s` fresh rounds. Write
`p = 2 ^ (-32)`, `a = 19 / 2 ^ 48`, `T = 2 S + 1`, `R_i = r_0 + … + r_(i-1)` (`elapsed r i`),
`R = R_h`, `L = R + s`, `V = N * p ^ L` and
`D = computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`.
For `32 < m`, `t_i ≤ r_i` in each layer and `L ≤ m`, the mean free count `V` satisfies

`V ≤ p ^ R * a ^ s * T + 9 + D + 2 * V * ∑_(i < h)
  p ^ (t_i) * (a ^ (r_i - t_i) * p ^ (R_i) * T + 8 * b)`.

Multiplying by `2 ^ (80 * L)` gives `Budget`. We use the whole leaf and gate counts in each
layer, so `price` bounds the chance of a new failure and can exceed one.

At `m = 114240 u` for `u ≥ 4`, take `r = (2663 u, 715 u)`, `t = (u, u)` and `s = 191 u`.
Then `L = 3569 u` and `m - 32 L = 32 u`. At reuse depth at most two with up to `m ^ 2` reused
gates, each read any number of times and depending on any table positions, this gives
`N ^ 52 ≤ S ^ 51`. This schedule needs `u ≥ 4`. For positive `u ≤ 3`, an exact integer check
outside Lean shows that at `b = m ^ 2` the budget does not rule out `S ^ 51 < N ^ 52`.

We cut at the reused gates. Their formulas and the cut output together have at most `2 S + 1`
input leaves since each gate outside the cut is read at most once
(`PNP.ReuseDepth.pieces_leafSize_le`). For every prefix of rounds, good or bad, we read the
reused gates at the completion that sets all free bits to zero. On a good prefix the earlier
layers have those values throughout the subcube. We plug them into the next layer's formulas
and restrict the formulas by the prefix. Holding that prefix fixed, we use fresh seeds to
shrink the formulas and bound the chance that any leaf of a smallest formula for a remaining
function survives the last rounds. Changing the plugged-in values leaves the input leaf
positions of the original formulas unchanged. So we average over the prefix only the leaf
counts at its free positions for the fixed all-false guesses. We charge failures
once, after all layers, using the second moment of the free count. On success we substitute
the constants into the output and shrink it on fresh seeds. The zero completion passes and at
most `2 ^ D` tables pass, so the free count exceeds the restricted formula size by at most `D`,
roughly the number of bits needed to write down a circuit within the cubic cutoff.

We compared the hypotheses by hand. This is our first size bound that allows `m ^ 2` reused
gates to read one another without limiting their reads, the table positions they see or how
many reused values feed each piece. The budget itself has no cap on `b`. Only the number of
layers is bounded. Guess and check limits the number of guessed gates to order `m`. The hybrid
does the same for heavy gates and limits the remaining reuse mass. Reuse mass limits reads,
cut width limits the reused values per piece, and depth one forbids nesting.
By `reuseDepthLE_one_iff` and `reuseDepthLE_succ`, the depth-two class contains the depth-one
class. Thus `mcspHardOn_depthTwo` implies the statement of `PNP.ReuseLadder.mcspHardOn_depthOne`
by `PNP.ReuseLadder.MCSPHardOn.mono`.

With the public one-round estimate the exponent falls from `15 / 14` at depth one
(`PNP.ReuseDepth.pow_fifteen_depthOne`) to `52 / 51` at depth two. A sharper one-round estimate
gives `13 / 12` at depth one (`PNP.ReuseDepthSharp.pow_thirteen_depthOne`); we do not use it
here. The rest of this paragraph is our calculation on paper, not in Lean. With the public
estimate it gives about `193 / 192` at depth three and puts the best exponent at depth two below
`1.0198`, far below `13 / 12`. With the sharper estimate it gives about `42 / 41` at depth two.
Even a one-round factor of exactly `2 ^ (-48)` (shrinkage exponent `3 / 2` with constant one)
gives only `27 / 26` there. So with shrinkage exponent `3 / 2` this restriction method cannot
reach at depth two the exponent of the `m ^ 2` target, the same `N ^ (13 / 12)` bound for
circuits with up to `m ^ 2` reused gates and no limit on how often each is read. A shrinkage
exponent above about `1.74` would change this calculation.

We use cslib-frontier's public one-round estimate, with factor `19 / 2 ^ 48` and additive
cost `4`.

Locality check by hand, outside Lean. On the merge-tree circuits behind
`PNP.Locality.not_MCSPHardLocal` the argument fails first at the `2 S + 1` leaf count.
It needs each gate to read at most two wires. One oracle query reads many table positions.
Unit-cost oracle gates also break the one-round shrinkage estimate. Separately, by our hand
count the reuse depth grows with `m`: 6, 61 and 977 at `m = 792`, `5808` and `100000`.
We did not check the wiring for that count in Lean. Thus the argument does not prove the
false `MCSPHardLocal`.

The argument is ours (2026-12-18). We checked the paper argument by hand before writing the
Lean statement. It extends the argument of `PNP.ReuseDepth.depthOne_budget` one layer at a time.
We know of no published statement of it, but we have not checked priority. As at depth one, a
circuit with `b` reused gates is a formula with `b` nondeterministic bits in the sense of Klauck
(2007, *One-way communication complexity and the Nečiporuk lower bound on formula size*, SIAM J.
Comput.).

NOT proved here are the exponent `13 / 12` at depth two (by our calculation on paper this
restriction method cannot reach it with shrinkage exponent `3 / 2`, with the public or the
sharper one-round estimate), an explicit size bound at reuse depth three or more (the budget
holds at every `h`, but we turn it into an exponent only at depth two), a stated size bound above
`m ^ 2` reused gates (the budget has no cap on `b`, but we state `52 / 51` only up to `m ^ 2`),
any bound at unbounded reuse depth, the `m ^ 2` target at unrestricted depth, any bound for the
merge-tree oracle circuits (whose reuse depth grows with `m` and whose oracle gates break the
fan-in-two count), `MCSPHard`, any lower bound for unrestricted circuits, or anything about
whether P equals NP. The witness circuit contains a formula for the same function, so it gives
no new lower bound for it.
-/

@[expose] public section

namespace PNP.ReuseDepthH

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth PNP.ReuseDepth
open scoped BigOperators

/-- Layers for the reused gates: each is below `h`, and every reused gate met first on a path
back from one of its inputs through unshared gates is in a strictly smaller layer. -/
def Layered {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (h : ℕ) (layer : Fin c.size → ℕ) :
    Prop :=
  ∀ g ∈ reusedGates c, layer g < h ∧
    ∀ i, ∀ j ∈ cutSources c ((c.program.lines g).wires i), layer j < layer g

/-- Reuse depth at most `h`. -/
def ReuseDepthLE {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (h : ℕ) : Prop :=
  ∃ layer : Fin c.size → ℕ, Layered c h layer

/-- Rounds used by the layers before layer `j`. -/
def elapsed (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => elapsed r j + r j

/-- The budget with denominators cleared (multiply the divided form by `2 ^ (80 * L)`). -/
def Budget (C m S b h s : ℕ) (r t : ℕ → ℕ) : Prop :=
  let L := elapsed r h + s
  let J := 48 * L
  2 ^ (m + J) ≤
    C ^ s * 2 ^ (J - 16 * s) * (2 * S + 1) +
    (9 + computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) * 2 ^ (J + 32 * L) +
    ∑ i ∈ Finset.range h,
      (2 * 2 ^ m * C ^ (r i - t i) *
        2 ^ (J - (48 * (r i - t i) + 32 * (elapsed r i + t i))) * (2 * S + 1) +
       16 * 2 ^ m * 2 ^ (J - 32 * t i) * b)

/-- Every reused gate below layer `j` is constant on the subcube of `ρ`, with the value it has
at the zero completion. -/
def Stable {n : ℕ} (c : Circuit signature n 1) (layer : Fin c.size → ℕ) (j : ℕ)
    (ρ : PartialAssignment (Fin n)) : Prop :=
  ∀ g : reusedGates c, layer g.val < j → ∀ x,
    c.program.trace interpretation (ρ.fill x) (.gate g.val) =
    c.program.trace interpretation (ρ.fill (fun _ => false)) (.gate g.val)

/-- Our bound on the chance that one more layer fails: the earlier layers are constant after
`R` rounds, but this layer is still nonconstant after `r` more. It uses the leaf and gate counts
of the whole circuit, so it can exceed one. -/
noncomputable def price (S b R r t : ℕ) : ℚ≥0 :=
  ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * ((19 / 2 ^ 48 : ℚ≥0) ^ (r - t) *
    ((2 : ℚ≥0) ^ 32)⁻¹ ^ R * (2 * (S : ℚ≥0) + 1) + 8 * (b : ℚ≥0))

/-- Depth zero means no reused gates. -/
theorem reuseDepthLE_zero_iff {σ : Signature} {n : ℕ} (c : Circuit σ n 1) :
    ReuseDepthLE c 0 ↔ reusedGates c = ∅ := by
  constructor
  · rintro ⟨layer, hl⟩
    exact Finset.eq_empty_of_forall_notMem fun g hg => Nat.not_lt_zero _ (hl g hg).1
  · intro he
    exact ⟨fun _ => 0, fun g hg => (Finset.eq_empty_iff_forall_notMem.mp he g hg).elim⟩

/-- At depth one no reused gate feeds another, even through unshared gates. -/
theorem reuseDepthLE_one_iff {n : ℕ} (c : Circuit signature n 1) :
    ReuseDepthLE c 1 ↔ DepthOne c := by
  constructor
  · rintro ⟨layer, hl⟩ g hg i
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    have := (hl g hg).2 i j hj
    have := (hl g hg).1
    omega
  · intro hd
    refine ⟨fun _ => 0, fun g hg => ⟨Nat.zero_lt_one, fun i j hj => ?_⟩⟩
    simp [hd g hg i] at hj

/-- The same labels work when we allow one more layer. -/
theorem reuseDepthLE_succ {σ : Signature} {n h : ℕ} (c : Circuit σ n 1) :
    ReuseDepthLE c h → ReuseDepthLE c (h + 1) := by
  rintro ⟨layer, hl⟩
  exact ⟨layer, fun g hg => ⟨by have := (hl g hg).1; omega, (hl g hg).2⟩⟩

/-- The guesses matter only on the reused gates met first behind the gate's inputs. -/
theorem expand_congr_sources {n : ℕ} (c : Circuit signature n 1) (g : Fin c.size)
    (τ ν : reusedGates c → Bool)
    (h : ∀ i, ∀ j : reusedGates c,
      j.val ∈ cutSources c ((c.program.lines g).wires i) → τ j = ν j) :
    expand c (reusedGates c) τ g = expand c (reusedGates c) ν g := by
  simp only [expand]; congr 1; funext a
  exact cut_congr c τ ν _ (fun j hj => h a j hj)

/-- Guesses that agree with the true values there give the gate's true value. -/
theorem expand_eval_of_agree {n : ℕ} (c : Circuit signature n 1) (g : Fin c.size)
    (τ : reusedGates c → Bool) (x : BitString n)
    (h : ∀ i, ∀ j : reusedGates c, j.val ∈ cutSources c ((c.program.lines g).wires i) →
        τ j = c.program.trace interpretation x (.gate j.val)) :
    (expand c (reusedGates c) τ g).eval interpretation x =
      c.program.trace interpretation x (.gate g) := by
  rw [expand_congr_sources c g τ (fun j => c.program.trace interpretation x (.gate j.val)) h,
    c.program.trace_gate]
  exact congrArg (interpretation _) (funext fun _ => cut_eval_trueGuess c (reusedGates c) x _)

/-- Changing the guesses keeps the number of input leaves in every set of addresses. -/
theorem expand_leafSizeIn_congr {n : ℕ} (c : Circuit signature n 1) (g : Fin c.size)
    (τ ν : reusedGates c → Bool) (A : Finset (Fin n)) :
    (expand c (reusedGates c) τ g).leafSizeIn A =
      (expand c (reusedGates c) ν g).leafSizeIn A := by
  simp only [expand, Formula.leafSizeIn_gate]
  exact Finset.sum_congr rfl fun a _ => cut_leafSizeIn_congr c _ τ ν A _

open Classical in
/-- Fix the prefix and apply `PNP.ReuseDepth.kill_rounds` to the next layer on fresh seeds.
Only the leaf counts for the all-false guesses need averaging over the prefix. -/
theorem kill_next {m h i R r t : ℕ} (hm : 32 < m) (hi : i < h) (ht : t ≤ r)
    (c : Circuit signature (2 ^ m) 1) (layer : Fin c.size → ℕ) (hl : Layered c h layer)
    (B : (Fin R → Fin (2 ^ 48) → BinaryField m) → Prop)
    (hB : ∀ k, ¬ B k → Stable c layer i (rounds hm k)) :
    (𝔼 z : (Fin R → Fin (2 ^ 48) → BinaryField m) ×
        (Fin r → Fin (2 ^ 48) → BinaryField m),
      if ¬ B z.1 ∧ ¬ Stable c layer (i + 1) (rounds hm (Fin.append z.1 z.2))
      then (1 : ℚ≥0) else 0) ≤
    price c.size (reusedGates c).card R r t := by
  exact kill_layer_le hm hi ht c layer (fun g hg => (hl g hg).2) (expand_eval_of_agree c)
    (expand_leafSizeIn_congr c) (Stable c layer) (fun _ _ => Iff.rfl) B hB

open Classical in
/-- Outside a set of prefixes of probability at most the sum of the layer prices, every
reused gate is constant. We count an earlier failure even if later rounds repair it. -/
theorem prefix_failure {m h : ℕ} (hm : 32 < m) (r t : ℕ → ℕ) (ht : ∀ i < h, t i ≤ r i)
    (c : Circuit signature (2 ^ m) 1) (layer : Fin c.size → ℕ) (hl : Layered c h layer) :
    ∃ B : (Fin (elapsed r h) → Fin (2 ^ 48) → BinaryField m) → Prop,
      (∀ k, ¬ B k → Stable c layer h (rounds hm k)) ∧
      (𝔼 k, if B k then (1 : ℚ≥0) else 0) ≤
        ∑ i ∈ Finset.range h, price c.size (reusedGates c).card (elapsed r i) (r i) (t i) := by
  exact exists_failure_prefix hm (elapsed r) r _ (Stable c layer)
    (fun _ _ hg => absurd hg (Nat.not_lt_zero _))
    (fun j => ⟨Fin.appendEquiv (elapsed r j) (r j), fun _ => rfl⟩)
    (fun i hi B hB => kill_next hm hi (ht i hi) c layer hl B hB)

open Classical in
/-- Shrink the cut output for `s` fresh rounds on good prefixes. Charge all bad prefixes
together at length `R` using `PNP.ReuseDepth.bad_free_le`. -/
theorem output_cost {m h R s : ℕ} (hm : 32 < m) (fit : R + s ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (layer : Fin c.size → ℕ) (hl : Layered c h layer)
    (B : (Fin R → Fin (2 ^ 48) → BinaryField m) → Prop)
    (hB : ∀ k, ¬ B k → Stable c layer h (rounds hm k)) :
    (2 : ℚ≥0) ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ (R + s) ≤
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ R * (19 / 2 ^ 48 : ℚ≥0) ^ s * (2 * (c.size : ℚ≥0) + 1) +
      9 + (computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) : ℚ≥0) +
      2 * (2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ (R + s)) *
        (𝔼 k, if B k then (1 : ℚ≥0) else 0) := by
  exact output_cost_le hm fit c hc B fun k hk g x => hB k hk g (hl g g.property).1 x

/-- **Reuse depth budget.** The 32-bit prefix fits since `32 < m`, which also gives
`(2 ^ 16) ^ 2 ≤ N` for shrinkage. Each layer shrinks for `r i - t i` rounds before its last
`t i` rounds. At most `m` rounds in all keep the zero completion within the cubic cutoff. -/
theorem reuseDepth_budget {m h : ℕ} (hm : 32 < m) (r t : ℕ → ℕ) (s : ℕ)
    (ht : ∀ i < h, t i ≤ r i) (fit : elapsed r h + s ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (hd : ReuseDepthLE c h) :
    Budget 19 m c.size (reusedGates c).card h s r t := by
  classical
  obtain ⟨layer, hl⟩ := hd
  obtain ⟨B, hB, hprob⟩ := prefix_failure hm r t ht c layer hl
  have cost := (output_cost hm fit c hc layer hl B hB).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hprob (by positivity)))
  let L := elapsed r h + s
  let J := 48 * L
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  let b := (reusedGates c).card
  have mono : Monotone (elapsed r) :=
    monotone_nat_of_le_succ fun i => Nat.le_add_right (elapsed r i) (r i)
  -- Clear the denominators in the output and in each summand separately.
  have bound : (2 : ℚ≥0) ^ (m + J) ≤
      19 ^ s * 2 ^ (J - 16 * s) * (2 * (c.size : ℚ≥0) + 1) +
      (9 + D) * 2 ^ (J + 32 * L) +
      ∑ i ∈ Finset.range h,
        (2 * 2 ^ m * 19 ^ (r i - t i) *
          2 ^ (J - (48 * (r i - t i) + 32 * (elapsed r i + t i))) * (2 * (c.size : ℚ≥0) + 1) +
         16 * 2 ^ m * 2 ^ (J - 32 * t i) * b) := by
    have scaled := mul_le_mul_of_nonneg_right cost
      (show (0 : ℚ≥0) ≤ 2 ^ (J + 32 * L) by positivity)
    refine le_trans (le_of_eq ?_) (scaled.trans_eq ?_)
    · rw [pow_add _ m J, pow_add _ J (32 * L), pow_mul _ 32 L, inv_pow, mul_mul_mul_comm,
        inv_mul_cancel₀ (by positivity), mul_one]
    rw [add_mul, Finset.mul_sum, Finset.sum_mul, add_assoc _ 9, add_mul]
    refine congrArg₂ (· + ·) (congrArg (· + _) ?_) (Finset.sum_congr rfl ?_)
    · rw [show J + 32 * L = J - 16 * s + (32 * elapsed r h + 48 * s) by dsimp [J, L]; omega,
        pow_add _ (J - 16 * s), pow_add _ (32 * elapsed r h), pow_mul _ 32, pow_mul _ 48 s,
        div_pow, inv_pow]
      field_simp
    intro i hi
    have ih : i < h := Finset.mem_range.mp hi
    have end_le : elapsed r i + r i ≤ elapsed r h := mono (Nat.succ_le_of_lt ih)
    have hit := ht i ih
    have hk : 48 * (r i - t i) + 32 * (elapsed r i + t i) ≤ J := by dsimp [J, L]; omega
    have ht' : 32 * t i ≤ J := by dsimp [J, L]; omega
    rw [pow_sub₀ _ (by positivity) hk, pow_sub₀ _ (by positivity) ht']
    simp only [price, Nat.mul_add, pow_add, pow_mul, inv_pow, div_pow]
    field_simp
    ring
  exact_mod_cast bound

/-- At `m = 114240 u`, the two layers spend `2663 u` and `715 u` rounds, including `u` final
rounds each to make the gates constant. The remaining `191 u` rounds shrink the output. -/
theorem pow_fifty_two_of_budget (u S b : ℕ) (hu : 4 ≤ u) (hb : b ≤ (114240 * u) ^ 2)
    (h : Budget 19 (114240 * u) S b 2 (191 * u)
      (fun i => if i = 0 then 2663 * u else 715 * u) (fun _ => u)) :
    (2 ^ (114240 * u) : ℕ) ^ 52 ≤ S ^ 51 := by
  exact pow_fifty_two_of_schedule u S b hu hb
    (elapsed (fun i => if i = 0 then 2663 * u else 715 * u)) rfl
    (by simp [elapsed]) (by simp [elapsed]; omega) h

/-- **Reuse depth two.** At `m = 114240 u` for `u ≥ 4`, a De Morgan circuit deciding the cubic
MCSP slice with at most `m ^ 2` reused gates in at most two layers has `N ^ 52 ≤ S ^ 51`. -/
theorem pow_fifty_two_depthTwo (u : ℕ) (hu : 4 ≤ u)
    (c : Circuit signature (2 ^ (114240 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (114240 * u))))
    (hd : ReuseDepthLE c 2) (hb : (reusedGates c).card ≤ (114240 * u) ^ 2) :
    (2 ^ (114240 * u) : ℕ) ^ 52 ≤ c.size ^ 51 := by
  exact pow_fifty_two_of_budget u c.size _ hu hb
    (reuseDepth_budget (by omega) _ _ (191 * u) (fun i _ => by split <;> omega)
      (by simp [elapsed]; omega) c hc hd)

/-- The same bound at arbitrarily large arities. -/
theorem frequently_pow_fifty_two_depthTwo :
    ∃ᶠ m in Filter.atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M m)) → ReuseDepthLE c 2 →
        (reusedGates c).card ≤ m ^ 2 → (2 ^ m : ℕ) ^ 52 ≤ c.size ^ 51 := by
  apply Filter.frequently_atTop.2
  intro n
  exact ⟨114240 * (n + 4), by omega, pow_fifty_two_depthTwo (n + 4) (by omega)⟩

/-- At most two layers of reused gates, at most `m ^ 2` of them, each read any number of
times: the magnification inequality at arbitrarily large arities. -/
theorem mcspHardOn_depthTwo :
    PNP.ReuseLadder.MCSPHardOn (fun m C => ReuseDepthLE C 2 ∧ (reusedGates C).card ≤ m ^ 2) :=
  PNP.ReuseLadder.mcspHardOn_of_frequently_pow (by decide : 51 < 52)
    (frequently_pow_fifty_two_depthTwo.mono fun _ hm C hC h => hm C hC h.1 h.2)

/-- A formula circuit reuses no gate, so it has reuse depth zero (`reuseDepthLE_zero_iff`). By
`reuseDepthLE_succ` it then meets every cap here. -/
theorem exists_circuit_meets_depthTwo_caps (m : ℕ) :
    ∃ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M m)) ∧ ReuseDepthLE c 0 := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (PNP.MoreReuse.M m)
  exact ⟨F.toCircuit, hF.toCircuit, (reuseDepthLE_zero_iff _).2 (reusedGates_toCircuit F)⟩

/-- We share only `m ^ 2 - 1` true constants and the old output. Each constant has at least
`2 ^ m` reads. Appending an AND of the old output with itself gives exactly two layers.
This shows only that our hypotheses differ from the earlier caps, including all three in
`PNP.ReuseLadder.InLadder`. The circuit contains a formula for the same function, so it gives
no new lower bound for that function. -/
theorem exists_depthTwo_beyond_caps (m : ℕ) (hm : 33 ≤ m) (f : BooleanFunction (2 ^ m)) :
    ∃ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single f) ∧ ReuseDepthLE c 2 ∧ ¬ DepthOne c ∧
        (reusedGates c).card = m ^ 2 ∧ m < 3 * (reusedGates c).card ∧
        ¬ PNP.ReuseLadder.InLadder m c ∧ ∀ k, CutWidthLE c k → m ^ 2 - 1 ≤ k := by
  exact exists_layered_beyond_caps m hm f

end PNP.ReuseDepthH
