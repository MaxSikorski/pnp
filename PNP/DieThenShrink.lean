/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import PNP.ReuseDepth.Survival
public import CslibFrontier.Computability.Circuit.Support
public import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Algebra.Order.BigOperators.Expect
import PNP.DieThenShrink.Count
import PNP.DieThenShrink.Rounds
import PNP.DieThenShrink.Moments
import PNP.DieThenShrink.Facts

/-!
# Two facts about the tables a circuit accepts

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?), our restriction-and-count arguments use two facts about the function `g` the circuit
computes.

* (P1) `g` accepts every centre (`AcceptsCentres`). A centre is the table we get by setting
  to zero every bit left free by exactly `R` rounds of cslib-frontier's polynomial restriction.
* (P2) `g` accepts at most `2 ^ D` tables (`Sparse`).

We state the argument for every function with both facts (`die_then_shrink`) and recover from it
the depth-one budget of `PNP/ReuseDepth.lean`. The statement of `depthOne_budget_of_facts` is
exactly that of `PNP.ReuseDepth.depthOne_budget`.

Take a circuit with `S` gates on `N = 2 ^ m` bits, where `32 < m`, computing a function `g`. Use
`d ≥ 2` coefficients per round and `R = q + r` rounds, and suppose `g` has (P1) for these `R`
rounds and (P2). Write `p = 2 ^ (-32)`, `T = 2 S + 1`, `μ = N * p ^ q` and `V = μ * p ^ r`.
Suppose that for every function, the average formula size after `r` fresh rounds is at most
`a ^ r` times its original formula size plus `8`. This is a property of the restriction. A prefix
of `q` rounds is live if some reused gate is still nonconstant. If the chance of a live prefix is
at most `ε`, then

`V ≤ p ^ q * a ^ r * T + 8 + D + p ^ r * min B (2 μ ε + 1)`.

Here `B` is the average free count with dead prefixes counted as zero. `depthOne_budget` uses the
second argument of the minimum. `reuseSupport_budget` uses the first.

Fix the prefix. If every reused gate is constant, plug its value into the cut output.
The guesses do not affect the input leaf count. There are at most `2 S + 1` input leaves
because each gate outside the reused set is read at most once and each gate reads at most
two wires. On average at most `p ^ q * T` leaves sit at free positions. We shrink the fixed
restricted function over fresh rounds. We never shrink a family that depends on the prefix.
The centre is accepted, so changing any of the inessential free bits still gives an accepted
table. Counting these tables bounds the free count by the formula size plus `D`. For a live
prefix we charge all its surviving bits. The second moment of the free count bounds this
charge in terms of the chance of a live prefix.

The MCSP slice has both facts. The centre's circuit stays within the cubic cutoff under
`Fits` (`M_acceptsCentres`). With `2 ^ 48` coefficients per round, up to `m` rounds fit
(`fits48`). With `2 ^ 50`, up to `m / 4` rounds still fit (`fits50`). In `M_sparse` we take
`D = computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`, roughly the number
of bits needed to write down a circuit within the cubic cutoff.

The function `centreTest` accepts exactly the centres. It has both facts with `D = m d R`
(`centreTest_facts`). At `R = 0` it differs from the MCSP slice (`centreTest_zero_ne_M`). For
`d = 2 ^ 48`, `1 ≤ R ≤ m` and `m d R < 2 ^ m`, the distinction is a paper argument only. So the
two facts do not single out MCSP: in Lean at `R = 0`, and on paper for those `R ≥ 1`.

Two budgets are instances in this file: the depth-one budget, and `reuseSupport_budget` for
circuits in which at most `2 ^ (32 q) / 4` table positions can be read by some reused gate,
directly or through other gates. The abstraction does not cover the two oldest rungs,
`PNP/LimitedReuse.lean` at `m / 6` reused gates and `PNP/MoreReuse.lean` at `m / 3`. They reach
the two facts only through cslib-frontier's formula lower bound for the whole function. The
reuse-mass, cut-width and hybrid rungs are not instances of `die_then_shrink` either: they shrink
a fixed family of formulas that determines the function on all inputs. `free_le_cost` is their
counting step, for any function with (P2). We do not restate their budgets here. We do not
restate here the budgets of `PNP/ReuseDepthSharp.lean` and `PNP/ReuseSupport.lean`.

We checked locality by hand, outside Lean. Our De Morgan gates read at most two wires, so
the oracle circuits behind `PNP.Locality.not_MCSPHardLocal` are outside the theorems' type,
and unit-cost oracle gates break both the leaf count `2 S + 1` and the use of the shrinkage
hypothesis on the cut output.

The abstraction is ours (2026-12-18). It restates our earlier arguments with the two facts
about MCSP named. We checked the paper argument by hand before writing the Lean statement.
We know of no published statement of this abstraction, but we have not checked priority. As in
`PNP.ReuseDepth`, a circuit with `b` reused gates is a formula with `b` nondeterministic bits in
the sense of Klauck (2007, *One-way communication complexity and the Nečiporuk lower bound on
formula size*, SIAM J. Comput.). The essential-position count and the count of accepted MCSP
tables adapt proofs from cslib-frontier's `MCSP/FormulaLowerBound.lean` and
`MCSP/Restrictions.lean` (copyright 2026 Uladzislau Artsemyeu, Apache-2.0).

This file proves no new bound. It names the two facts about the MCSP slice that the reuse
route uses and shows that the depth-one budget of `PNP/ReuseDepth.lean` needs nothing else about
the function. We have NOT proved here any new lower bound for MCSP, or that a cheap circuit for
some function with both facts limits what this argument can prove (a paper argument only). We do
not prove the `m ^ 2` target (the same `N ^ (13 / 12)` bound for circuits with up to `m ^ 2`
reused gates and no limit on how often each is read), `MCSPHard`, any lower bound for
unrestricted circuits, or anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.DieThenShrink

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString PNP.LimitedReuse
open scoped BigOperators

/-- One vector of `d` field coefficients for each of `R` rounds. -/
abbrev Seeds (m d R : ℕ) := Fin R → Fin d → BinaryField m

/-- Apply the polynomial restrictions in order. A position survives a round when the
first 32 bits of its hash are zero. -/
noncomputable def rounds {m d R : ℕ} (hm : 32 < m)
    (ks : Seeds m d R) : PartialAssignment (Fin (2 ^ m)) :=
  polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)

/-- (P1) Every choice of seeds for exactly `R` rounds gives an accepted zero completion. -/
def AcceptsCentres {m : ℕ} (hm : 32 < m) (d R : ℕ)
    (g : BooleanFunction (2 ^ m)) : Prop :=
  ∀ ks : Seeds m d R,
    g ((rounds hm ks).fill (fun _ => false)) = true

/-- (P2) At most `2 ^ D` tables pass the test. -/
def Sparse (m D : ℕ) (g : BooleanFunction (2 ^ m)) : Prop :=
  (Restrictions.acceptingTables g).card ≤ 2 ^ D

/-- The chance that a given position stays free for one round with at least one coefficient. -/
noncomputable def p : ℚ≥0 := ((2 : ℚ≥0) ^ 32)⁻¹

/-- Every reused gate takes the same value on all completions of this prefix.
The value may depend on the prefix. -/
def Dead {m d q : ℕ} (hm : 32 < m)
    (c : Circuit signature (2 ^ m) 1) (ks : Seeds m d q) : Prop :=
  ∀ i : reusedGates c, ∀ x y,
    c.program.trace interpretation ((rounds hm ks).fill x) (.gate i.val) =
    c.program.trace interpretation ((rounds hm ks).fill y) (.gate i.val)

open Classical in
/-- The contribution of live prefixes to the average number of free positions. -/
noncomputable def badFree {m : ℕ} (hm : 32 < m)
    (d q : ℕ) (c : Circuit signature (2 ^ m) 1) : ℚ≥0 :=
  𝔼 ks : Seeds m d q,
    if ¬ Dead hm c ks then ((rounds hm ks).free.card : ℚ≥0) else 0

/-- The circuit cost of a centre with a 32-bit hash prefix fits the cubic cutoff. -/
def Fits (m d R : ℕ) : Prop :=
  1 + R * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * 32 + 6) ≤
    polynomialRestrictionCutoff 16 m

open Classical in
/-- Accept a table exactly when some choice of seeds gives it as a centre. -/
noncomputable def centreTest {m : ℕ} (hm : 32 < m) (d R : ℕ) :
    BooleanFunction (2 ^ m) :=
  fun x => decide (∃ ks : Seeds m d R,
    x = (rounds hm ks).fill (fun _ => false))

/-! ## Counting accepted tables -/

/-- If one completion is accepted, at most `D` free positions are inessential
to the restricted function. -/
theorem restriction_loss {m D : ℕ} {g : BooleanFunction (2 ^ m)}
    (h₂ : Sparse m D g)
    (ρ : PartialAssignment (Fin (2 ^ m)))
    (center : BitString (2 ^ m))
    (hc : ρ.Agrees center) (ha : g center = true) :
    ρ.free.card ≤
      (Restrictions.essentialPositions (g ∘ ρ.fill) ρ.free).card + D := by
  exact free_le_essential_add h₂ ρ center hc ha

/-- The restricted formula needs a leaf for each essential free position.
At most `D` other positions stay free. -/
theorem card_free_le {m d R D : ℕ} (hm : 32 < m)
    {g : BooleanFunction (2 ^ m)}
    (h₁ : AcceptsCentres hm d R g) (h₂ : Sparse m D g)
    (ks : Seeds m d R) :
    (rounds hm ks).free.card ≤
      formulaSize (g ∘ (rounds hm ks).fill) + D := by
  exact free_le_formulaSize_add h₂ (rounds hm ks) (h₁ ks)

/-- If a fixed family determines `g` on all inputs, each essential free position
must affect at least one restricted member of the family. -/
theorem free_le_cost {m D : ℕ} {g : BooleanFunction (2 ^ m)}
    (h₂ : Sparse m D g)
    {ι : Type} [Fintype ι] (F : ι → Formula signature (2 ^ m))
    (determines : ∀ x y,
      (∀ i, (F i).eval interpretation x = (F i).eval interpretation y) →
      g x = g y)
    (ρ : PartialAssignment (Fin (2 ^ m)))
    (center : BitString (2 ^ m))
    (hc : ρ.Agrees center) (ha : g center = true) :
    ρ.free.card ≤
      (∑ i, formulaSize ((F i).eval interpretation ∘ ρ.fill)) + D := by
  exact free_le_sum_formulaSize_add h₂ F determines ρ center hc ha

/-! ## Prefixes and fresh rounds -/

/-- Earlier rounds take precedence. A position stays free if it survives both lists. -/
theorem rounds_append {m d q r : ℕ} (hm : 32 < m) (ks : Seeds m d q) (ls : Seeds m d r) :
    (rounds hm (Fin.append ks ls)).fill = (rounds hm ks).fill ∘ (rounds hm ls).fill ∧
    (rounds hm (Fin.append ks ls)).free = (rounds hm ks).free ∩ (rounds hm ls).free := by
  have eq (j : ℕ) : rounds (d := d) (R := j) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq (q + r), eq q, eq r]
  exact restrictions_append_any hm ks ls

/-- Every weight contributes to the mean in proportion to its chance of survival. -/
theorem expect_sum_free {m d : ℕ} (hm : 32 < m) (hd : 1 ≤ d) (r : ℕ) (w : Fin (2 ^ m) → ℕ) :
    (𝔼 ks : Seeds m d r, ((∑ i ∈ (rounds hm ks).free, w i : ℕ) : ℚ≥0)) =
      p ^ r * (∑ i, w i : ℕ) := by
  have eq : rounds (d := d) (R := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact expect_free_weight_any hm hd r w

/-- For any event, the second moment bounds its share of the free count by twice the
mean times the probability of the event, plus one. -/
theorem bad_free_le {m d : ℕ} (hm : 32 < m) (hd : 2 ≤ d) (r : ℕ)
    (bad : Seeds m d r → Prop) [DecidablePred bad] :
    (𝔼 ks, if bad ks then ((rounds hm ks).free.card : ℚ≥0) else 0) ≤
      2 * (2 ^ m * p ^ r) * (𝔼 ks, if bad ks then (1 : ℚ≥0) else 0) + 1 := by
  have eq : rounds (d := d) (R := r) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact bad_free_le_any hm hd r bad

/-- Seeds that leave some position of `U` free contribute at most `|U| p ^ q (1 + N p ^ q)`
to the average free count (the other seeds count as zero). We count pairs of surviving
positions with the first in `U`; the diagonal adds one survivor for each surviving position
in `U`. -/
theorem free_hit_le {m d q : ℕ} (hm : 32 < m) (hd : 2 ≤ d) (U : Finset (Fin (2 ^ m))) :
    (𝔼 ks : Seeds m d q, if Disjoint U (rounds hm ks).free then (0 : ℚ≥0)
      else ((rounds hm ks).free.card : ℚ≥0)) ≤ U.card * p ^ q * (1 + 2 ^ m * p ^ q) := by
  have eq : rounds (d := d) (R := q) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact free_hit_le_any hm hd U

open Classical in
/-- Fix the prefix. Shrink the cut output if every reused gate is constant.
Otherwise charge the expected number of positions that survive the fresh rounds. -/
theorem expect_after_prefix_le {m d D : ℕ} (hm : 32 < m) (hd : 1 ≤ d)
    (q r : ℕ) (a : ℚ≥0)
    (hs : ∀ f : BooleanFunction (2 ^ m),
      (𝔼 ls : Seeds m d r,
        (formulaSize (f ∘ (rounds hm ls).fill) : ℚ≥0)) ≤
          a ^ r * formulaSize f + 8)
    {g : BooleanFunction (2 ^ m)}
    (h₁ : AcceptsCentres hm d (q + r) g)
    (h₂ : Sparse m D g)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single g))
    (ks : Seeds m d q) :
    (𝔼 ls : Seeds m d r, ((rounds hm (Fin.append ks ls)).free.card : ℚ≥0)) ≤
      a ^ r * (((GuessCheck.cut c (reusedGates c) (fun _ => false) (c.outputs 0)).leafSizeIn
          (rounds hm ks).free : ℕ) : ℚ≥0) + 8 + D +
        p ^ r * (if ¬ Dead hm c ks then ((rounds hm ks).free.card : ℚ≥0) else 0) := by
  by_cases h : Dead hm c ks
  · rw [ite_eq_right (not_not.mpr h), mul_zero, add_zero]
    let f := g ∘ (rounds hm ks).fill
    let ν := fun i : reusedGates c => c.program.trace interpretation
      ((rounds hm ks).fill (fun _ => false)) (.gate i.val)
    have hν := PNP.ReuseDepth.output_eq_cut_of_constant c hc (rounds hm ks) ν
      (fun i x => h i x (fun _ => false))
    have hf : (formulaSize f : ℚ≥0) ≤
        ((GuessCheck.cut c (reusedGates c) (fun _ => false) (c.outputs 0)).leafSizeIn
          (rounds hm ks).free : ℚ≥0) := by
      unfold f
      rw [hν, PNP.ReuseDepth.cut_leafSizeIn_congr c _ (fun _ => false) ν]
      exact Nat.cast_le.mpr (formulaSize_comp_fill_le_leafSizeIn (fun _ => rfl) _)
    have cost (ls : Seeds m d r) : ((rounds hm (Fin.append ks ls)).free.card : ℚ≥0) ≤
        (formulaSize (f ∘ (rounds hm ls).fill) : ℚ≥0) + D := by
      have hcost := card_free_le hm h₁ h₂ (Fin.append ks ls)
      rw [(rounds_append hm ks ls).1, ← Function.comp_assoc] at hcost
      exact (Nat.cast_le.mpr hcost).trans_eq (Nat.cast_add _ _)
    refine (Finset.expect_le_expect fun ls _ => cost ls).trans ?_
    rw [Finset.expect_add_distrib, Fintype.expect_const]
    exact add_le_add_left ((hs f).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hf (by positivity)) _)) _
  · rw [ite_eq_left h]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hfree (ls : Seeds m d r) := (rounds_append hm ks ls).2
    simp only [hfree]
    simpa only [Finset.sum_boole, Finset.filter_mem_eq_inter, Nat.cast_id,
      Finset.univ_inter, Finset.inter_comm] using
        (expect_sum_free hm hd r (fun i => if i ∈ (rounds hm ks).free then 1 else 0)).le

open Classical in
/-- Average over prefixes, using uniform shrinkage on fresh rounds. We can charge
live prefixes directly or use any upper bound `ε` on their probability. -/
theorem die_then_shrink {m d D : ℕ} (hm : 32 < m) (hd : 2 ≤ d)
    (q r : ℕ) (a ε : ℚ≥0)
    (hs : ∀ f : BooleanFunction (2 ^ m),
      (𝔼 ls : Seeds m d r,
        (formulaSize (f ∘ (rounds hm ls).fill) : ℚ≥0)) ≤
          a ^ r * formulaSize f + 8)
    {g : BooleanFunction (2 ^ m)}
    (h₁ : AcceptsCentres hm d (q + r) g)
    (h₂ : Sparse m D g)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single g))
    (hbad : (𝔼 ks : Seeds m d q,
      if ¬ Dead hm c ks then (1 : ℚ≥0) else 0) ≤ ε) :
    (2 : ℚ≥0) ^ m * p ^ (q + r) ≤
      p ^ q * a ^ r * (2 * (c.size : ℚ≥0) + 1) + 8 + D +
      p ^ r * min (badFree hm d q c)
        (2 * (2 ^ m * p ^ q) * ε + 1) := by
  have hd' : 1 ≤ d := by omega
  let Y := GuessCheck.cut c (reusedGates c) (fun _ => false) (c.outputs 0)
  let count {j : ℕ} (ks : Seeds m d j) := ((rounds hm ks).free.card : ℚ≥0)
  have mean : (𝔼 ks : Seeds m d (q + r), count ks) = 2 ^ m * p ^ (q + r) := by
    simpa [count, mul_comm] using expect_sum_free hm hd' (q + r) (fun _ => 1)
  have out : (𝔼 ks : Seeds m d q, (Y.leafSizeIn (rounds hm ks).free : ℚ≥0)) ≤
      p ^ q * (2 * (c.size : ℚ≥0) + 1) := by
    have w := expect_sum_free hm hd' q (fun i => Y.leafSizeIn {i})
    simp only [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ] at w
    have size : Y.leafSize ≤ 2 * c.size + 1 :=
      (Nat.le_add_left _ _).trans (PNP.ReuseDepth.pieces_leafSize_le c (fun _ => false))
    exact w.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity))
  have loss : badFree hm d q c ≤ 2 * (2 ^ m * p ^ q) * ε + 1 :=
    (bad_free_le hm hd q (fun ks => ¬ Dead hm c ks)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hbad (by positivity)) 1)
  rw [min_eq_left loss, ← mean, ← Fintype.expect_equiv (Fin.appendEquiv q r)
    (fun x => count (Fin.append x.1 x.2)) _ (fun _ => rfl), Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun ks _ =>
    expect_after_prefix_le hm hd' q r a hs h₁ h₂ c hc ks).trans ?_
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  rw [mul_comm (p ^ q), mul_assoc]
  exact add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left out (by positivity)) _) _) _

/-! ## The two budgets -/

/-- At `2 ^ 48` coefficients these are exactly the rounds used at reuse depth one. -/
theorem rounds_eq_reuseDepth {m R : ℕ} (hm : 32 < m) (ks : Seeds m (2 ^ 48) R) :
    rounds hm ks = PNP.ReuseDepth.rounds hm ks := by
  rw [rounds, PNP.ReuseDepth.rounds]

/-- Iterating the one-round estimate gives uniform shrinkage with additive cost eight. -/
theorem shrink48 {m : ℕ} (hm : 32 < m) (r : ℕ) (f : BooleanFunction (2 ^ m)) :
    (𝔼 ls : Seeds m (2 ^ 48) r, (formulaSize (f ∘ (rounds hm ls).fill) : ℚ≥0)) ≤
      (19 / 2 ^ 48 : ℚ≥0) ^ r * formulaSize f + 8 := by
  simp_rw [rounds_eq_reuseDepth]
  exact PNP.ReuseDepth.shrink_rounds hm r f

/-- The MCSP slice accepts each centre whose circuit cost fits the cutoff. -/
theorem M_acceptsCentres {m d R : ℕ} (hm : 32 < m)
    (hfit : Fits m d R) :
    AcceptsCentres hm d R (PNP.MoreReuse.M m) := by
  intro ks
  have eq : rounds (d := d) (R := R) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  rw [eq]
  exact M_accepts_centre_of_cost hm hfit ks

/-- Counting circuits bounds the number of tables accepted by the MCSP slice. -/
theorem M_sparse (m : ℕ) :
    Sparse m (computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m))
      (PNP.MoreReuse.M m) := by
  exact card_acceptingTables_M_le m

/-- With `2 ^ 48` coefficients per round, up to `m` rounds fit. -/
theorem fits48 {m R : ℕ} (h : R ≤ m) :
    Fits m (2 ^ 48) R := by
  exact cost_le_cutoff_48 h

/-- With `2 ^ 50` coefficients per round, up to `m / 4` rounds still fit. -/
theorem fits50 {m R : ℕ} (h : 4 * R ≤ m) :
    Fits m (2 ^ 50) R := by
  exact cost_le_cutoff_50 h

open Classical in
/-- At reuse depth one, shrink the reused gates for `r - t` rounds and bound the
chance that any of their remaining leaves survives the last `t` rounds. -/
theorem expect_notDead_le_of_depthOne {m : ℕ} (hm : 32 < m) {r t : ℕ} (ht : t ≤ r)
    (c : Circuit signature (2 ^ m) 1) (hd : PNP.ReuseDepth.DepthOne c) :
    (𝔼 ks : Seeds m (2 ^ 48) r, if ¬ Dead hm c ks then (1 : ℚ≥0) else 0) ≤
      p ^ t * ((19 / 2 ^ 48 : ℚ≥0) ^ (r - t) * (2 * (c.size : ℚ≥0) + 1) +
        8 * ((reusedGates c).card : ℚ≥0)) := by
  let τ : reusedGates c → Bool := fun _ => false
  let G := fun i : reusedGates c => GuessCheck.expand c (reusedGates c) τ i.val
  have kill := PNP.ReuseDepth.kill_rounds hm ht G
  rw [Fintype.card_coe] at kill
  refine le_trans ?_ (kill.trans ?_)
  · refine Finset.expect_le_expect fun ks _ => ?_
    by_cases h : Dead hm c ks
    · rw [ite_eq_right (not_not.mpr h)]
      exact zero_le
    rw [ite_eq_left h]
    refine le_of_eq (ite_eq_left ?_).symm
    unfold Dead at h
    push Not at h
    obtain ⟨i, x, y, ne⟩ := h
    refine ⟨i, x, y, ?_⟩
    rw [rounds_eq_reuseDepth] at ne
    simpa only [G, PNP.ReuseDepth.expand_computes_of_depthOne hd τ i.property] using ne
  · have size : (∑ i, (G i).leafSize) ≤ 2 * c.size + 1 :=
      (Nat.le_add_right _ _).trans (PNP.ReuseDepth.pieces_leafSize_le c τ)
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left (by exact_mod_cast size) (by positivity)) _) (by positivity)

/-- The depth-one budget for any function with both facts. The prefix takes `r`
rounds and the output gets `s` fresh rounds. The hypothesis `r + s ≤ m` is unused here, since
(P1) does its work; it keeps the statement in line with `PNP.ReuseDepth.depthOne_budget`. -/
theorem depthOne_budget {m D : ℕ} (hm : 32 < m)
    (r s t : ℕ) (ht : t ≤ r) (_hrs : r + s ≤ m)
    {g : BooleanFunction (2 ^ m)}
    (h₁ : AcceptsCentres hm (2 ^ 48) (r + s) g)
    (h₂ : Sparse m D g)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single g))
    (hd : PNP.ReuseDepth.DepthOne c) :
    2 ^ (m + 32 * t + 48 * (s + (r - t))) ≤
      19 ^ s * 2 ^ (32 * (s + t) + 48 * (r - t)) * (2 * c.size + 1) +
      2 * 2 ^ m * 19 ^ (r - t) * 2 ^ (48 * s) * (2 * c.size + 1) +
      16 * 2 ^ m * 2 ^ (48 * (s + (r - t))) * (reusedGates c).card +
      (9 + D) * 2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) := by
  let a := (19 / 2 ^ 48 : ℚ≥0)
  let T := 2 * (c.size : ℚ≥0) + 1
  have hp : p ^ s ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by norm_num))
  have budget : (2 : ℚ≥0) ^ m * p ^ (r + s) ≤ p ^ r * a ^ s * T + 9 + D +
      2 * (2 ^ m * p ^ (r + s)) * p ^ t * (a ^ (r - t) * T + 8 * (reusedGates c).card) := by
    have h := die_then_shrink hm (by decide : 2 ≤ 2 ^ 48) r s a _ (shrink48 hm s)
      h₁ h₂ c hc (expect_notDead_le_of_depthOne hm ht c hd)
    refine h.trans ((add_le_add_right
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) _).trans ?_)
    change p ^ r * a ^ s * T + 8 + D + p ^ s * (2 * (2 ^ m * p ^ r) *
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
  unfold T at bound
  exact_mod_cast bound

/-- When no free position feeds a reused gate, every reused gate is constant. -/
theorem dead_of_disjoint {m d q : ℕ} (hm : 32 < m) (c : Circuit signature (2 ^ m) 1)
    (ks : Seeds m d q)
    (h : Disjoint ((reusedGates c).biUnion c.program.gateSupport) (rounds hm ks).free) :
    Dead hm c ks := by
  intro i x y
  apply Program.trace_congr
  intro j hj
  rw [Program.wireSupport_gate] at hj
  have fixed := Finset.disjoint_left.mp h (Finset.mem_biUnion.mpr ⟨i.val, i.property, hj⟩)
  rw [PartialAssignment.mem_free] at fixed
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fixed
  rw [PartialAssignment.fill_of_eq_some hb, PartialAssignment.fill_of_eq_some hb]

/-- The support budget for any function with both facts. If at most `2 ^ (32 q) / 4` table
positions can be read by some reused gate, directly or through other gates, live prefixes cost
at most half the expected free count after the fresh rounds. The hypothesis `q + r ≤ m` is
unused here; the MCSP instance needs it for `fits48`. -/
theorem reuseSupport_budget (m q r : ℕ) (hm : 32 < m)
    (_hr : q + r ≤ m) (hq : 32 * q ≤ m)
    {D : ℕ} {g : BooleanFunction (2 ^ m)}
    (h₁ : AcceptsCentres hm (2 ^ 48) (q + r) g)
    (h₂ : Sparse m D g)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single g))
    (hu : 4 * ((reusedGates c).biUnion c.program.gateSupport).card ≤ 2 ^ (32 * q)) :
    2 ^ (m + 16 * r) ≤
      2 * 19 ^ r * (2 * c.size + 1) +
      2 * (8 + D) * 2 ^ (32 * q + 48 * r) := by
  let U := (reusedGates c).biUnion c.program.gateSupport
  let μ := (2 : ℚ≥0) ^ m * p ^ q
  have hμ : 1 ≤ μ := by
    unfold μ
    rw [p, inv_pow, ← pow_mul, le_mul_inv_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hq
  have hU : 4 * ((U.card : ℚ≥0) * p ^ q) ≤ 1 := by
    rw [← mul_assoc, p, inv_pow, ← pow_mul, mul_inv_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hu
  -- A live prefix must leave some position of U free.
  have hit : badFree hm (2 ^ 48) q c ≤ U.card * p ^ q * (1 + μ) := by
    refine le_trans ?_ (free_hit_le (q := q) (d := 2 ^ 48) hm (by decide) U)
    unfold badFree
    refine Finset.expect_le_expect fun ks _ => ?_
    by_cases h : Disjoint U (rounds hm ks).free
    · rw [ite_eq_left h, ite_eq_right (not_not.mpr (dead_of_disjoint hm c ks h))]
    · rw [ite_eq_right h]
      split <;> simp
  have loss : 2 * badFree hm (2 ^ 48) q c ≤ μ := by
    apply le_of_mul_le_mul_left _ (show (0 : ℚ≥0) < 2 by norm_num)
    calc
      _ ≤ 2 * (2 * (U.card * p ^ q * (1 + μ))) := by gcongr
      _ = 4 * (U.card * p ^ q) * (1 + μ) := by ring
      _ ≤ 1 * (μ + μ) := by gcongr
      _ = _ := by ring
  have h := die_then_shrink hm (by decide : 2 ≤ 2 ^ 48) q r (19 / 2 ^ 48) 1
    (shrink48 hm r) h₁ h₂ c hc
    (Finset.expect_le Finset.univ_nonempty fun _ _ => by split <;> simp)
  have budget : (2 : ℚ≥0) ^ m * p ^ (q + r) ≤
      2 * (p ^ q * (19 / 2 ^ 48) ^ r * (2 * (c.size : ℚ≥0) + 1) + 8 + D) := by
    apply le_of_add_le_add_right (a := (2 : ℚ≥0) ^ m * p ^ (q + r))
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [mul_add, mul_left_comm (2 : ℚ≥0) (p ^ r)]
    refine add_le_add le_rfl ?_
    rw [pow_add, ← mul_assoc ((2 : ℚ≥0) ^ m), mul_comm _ (p ^ r)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ loss
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have bound : (2 : ℚ≥0) ^ (m + 16 * r) ≤
      2 * 19 ^ r * (2 * (c.size : ℚ≥0) + 1) +
      2 * (8 + D) * 2 ^ (32 * q + 48 * r) := by
    have scaled := mul_le_mul_of_nonneg_right budget
      (show (0 : ℚ≥0) ≤ 2 ^ (32 * q + 48 * r) by positivity)
    refine le_trans (le_of_eq ?_) (scaled.trans_eq ?_)
    · rw [pow_add _ m, mul_assoc, p, inv_pow, ← pow_mul,
        show 32 * q + 48 * r = 32 * (q + r) + 16 * r by omega,
        pow_add _ (32 * (q + r)), inv_mul_cancel_left₀ (by positivity)]
    · simp only [p, pow_add, pow_mul, div_pow, inv_pow]
      field_simp
      ring
  exact_mod_cast bound

/-- The two facts about the MCSP slice recover the exact depth-one budget. -/
theorem depthOne_budget_of_facts {m : ℕ} (hm : 32 < m) (r s t : ℕ) (ht : t ≤ r)
    (hrs : r + s ≤ m) (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (hd : PNP.ReuseDepth.DepthOne c) :
    2 ^ (m + 32 * t + 48 * (s + (r - t))) ≤
      19 ^ s * 2 ^ (32 * (s + t) + 48 * (r - t)) * (2 * c.size + 1) +
      2 * 2 ^ m * 19 ^ (r - t) * 2 ^ (48 * s) * (2 * c.size + 1) +
      16 * 2 ^ m * 2 ^ (48 * (s + (r - t))) * (reusedGates c).card +
      (9 + computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) *
        2 ^ (32 * (r + s + t) + 48 * (s + (r - t))) := by
  exact depthOne_budget hm r s t ht hrs (M_acceptsCentres hm (fits48 hrs)) (M_sparse m) c hc hd

/-! ## A second function with both facts -/

/-- Each seed gives a centre, and there are at most `2 ^ (m d R)` seeds. -/
theorem centreTest_facts {m : ℕ} (hm : 32 < m) (d R : ℕ) :
    AcceptsCentres hm d R (centreTest hm d R) ∧
    Sparse m (m * d * R) (centreTest hm d R) := by
  refine ⟨fun ks => ?_, card_acceptingTables_le_seeds (by omega) (rounds hm) _ fun x hx => ?_⟩
  · simp only [centreTest, decide_eq_true_eq]
    exact ⟨ks, rfl⟩
  · simpa only [centreTest, decide_eq_true_eq] using hx

/-- With no rounds the only centre is the all-zero table, so the centre test rejects
the all-one table. The MCSP slice accepts it. -/
theorem centreTest_zero_ne_M {m : ℕ} (hm : 32 < m) (d : ℕ) :
    centreTest hm d 0 ≠ PNP.MoreReuse.M m := by
  intro h
  have yes : PNP.MoreReuse.M m (fun _ => true) = true := by
    rw [PNP.MoreReuse.M, GapMCSP.slice_yesSet_eq_true_iff]
    have ht : (truthTable m).symm (fun _ => true) = fun _ => true := by
      funext x
      rw [truthTable_symm_apply]
    rw [ht]
    apply le_trans (b := 1)
    · simpa using complexity_ite_mem_le (n := m) (fun _ => true) ∅ true
    · rw [polynomialRestrictionCutoff]
      exact Nat.le_add_right 1 _
  rw [← h, centreTest, decide_eq_true_eq] at yes
  obtain ⟨ks, heq⟩ := yes
  rw [rounds, List.ofFn_zero, polynomialRestrictions_nil, PartialAssignment.fill_empty] at heq
  exact Bool.noConfusion (congrFun heq ⟨0, by positivity⟩)

end PNP.DieThenShrink
