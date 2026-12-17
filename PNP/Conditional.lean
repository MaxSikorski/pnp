/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookMain
public import CslibFrontier.Computability.Complexity.FineGrained.Exponents
public import CslibFrontier.Computability.MCSP.Magnification
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
public import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# What would suffice: two open hypotheses that imply P ≠ NP

Two hypotheses from the current literature are already proved, in cslib-frontier, to imply
`P ≠ NP` in cslib-frontier's own terms. This file carries both implications over to our
statement (`PNP.PvsNP`) and to Cook's (`PNP.Cook.PvsNP`, through the bridge `Cook.PvsNP_iff`).
Each hypothesis implies P ≠ NP, so each is at least as hard to prove as P ≠ NP itself. Both are
open.

* `not_PvsNP_of_SH`, `not_CookPvsNP_of_SH`: the **Satisfiability Hypothesis** (SH; MIT Hardness
  Group, *ETH is Dead, Long Live SH*, 2026) implies P ≠ NP. SH (cslib-frontier's
  `Cslib.Complexity.SH`) says: for no fixed `p` with `0 < p < 1`, and no constants `C` and `e`,
  does a deterministic multi-tape machine decide CNF satisfiability within a constant times
  `2 ^ (C * (size + 1) ^ p) * (L + 1) ^ e` steps, where `size` counts occurring variables,
  clauses and literal occurrences and `L` is the length of the formula's binary encoding. The
  exponential time hypothesis (ETH) implies SH, not the other way round. Two lab manuscripts from
  the fall of 2026 refute ETH with Lean proofs (not yet refereed, and not checked by this file;
  cslib-frontier's port is `Cslib.Complexity.CountingNativeEndpoint.not_ETH`); even so, SH
  stays open.
* `not_PvsNP_of_MCSPHard`, `not_CookPvsNP_of_MCSPHard`: **hardness magnification for MCSP**
  (McKay, Murray and Williams 2019, Theorem 1.4, third bullet), as cslib-frontier specializes it
  in `Cslib.MCSP.P_ne_NP_of_yesSet_hard`: the decision problem MCSP[s] instead of its search
  version, no oracle, fan-in-2 De Morgan circuits counting every gate, and a bound on size alone.
  Each specialization keeps the hypothesis at least as strong as the paper's. `MCSPHard` says:
  for every `c > 0` there are a threshold schedule `s` and an arity `n` such that deciding which
  `2 ^ n`-bit truth tables have De Morgan circuits of at most `s n` gates (the `2 ^ n`-bit slice
  of MCSP[s]) needs more than `2 ^ n * c * (n + s n + 1) ^ c` gates. It even implies
  NP ⊄ P/poly (`Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_hard`).
* `MCSPHardAtCutoff` fixes the schedule to cslib-frontier's cubic cutoff
  `polynomialRestrictionCutoff 16` (about `26 * 2 ^ 48 * n ^ 3`), the threshold at which
  cslib-frontier proves an unconditional formula lower bound for the same language
  (`formula_lower_bound_at_cutoff`: for all large `N`, formulas for the `N`-bit slice need `L`
  leaves with `N ^ 4 ≤ 2 ^ 131 * L ^ 3`, so `Ω(N ^ (4/3))`). The hypothesis asks for circuits
  instead of formulas: a circuit may reuse a gate's value, a formula may not. Its bound,
  `N * c * (log₂ N + s + 1) ^ c` at some `N` for each `c`, beats `N` times every fixed power of
  `log₂ N`, yet is asymptotically smaller than `N ^ (4/3)`. Because of the cutoff's huge
  constant it is smaller only for astronomically long truth tables (at `c = 1`, from about
  `N = 2 ^ 365`). For `n` up to at least 64 the cutoff exceeds `n * 2 ^ n + n`, the size of a
  disjunctive normal form, so those slices accept every truth table and cost one gate
  (`complexity_slice_le_one_of_all_yes`); a witness needs a larger `n`. No superlinear lower
  bound for general circuits is known for any explicit problem in NP, and arguments that still
  work when small oracle gates are free cannot cross this threshold: the locality barrier (Chen,
  Hirahara, Oliveira, Pich, Rajgopal and Santhanam 2020), whose oracle circuits for MCSP[s] are
  in cslib-frontier as `Cslib.MCSP.localCircuitClass_MCSP`.

What this does NOT prove: either hypothesis, or anything about whether P equals NP. These
theorems fix, against our exact statement and Cook's, what a proof of either hypothesis would
settle.
-/

@[expose] public section

namespace PNP.Conditional

open Cslib.Complexity Cslib.MCSP Cslib.Circuits Cslib.Circuits.Boolean Filter

/-! ## The Satisfiability Hypothesis -/

/-- **SH implies P ≠ NP**, for our statement. Under SH, 3-SAT is outside cslib-frontier's P on
CNF formulas (`SH.ThreeSAT_notMem_P`), so P and NP on CNF formulas differ (`SH.P_ne_NP`). P = NP
would instead put SAT in P (`Inherited.PvsNP_iff_SAT_mem_P`) and so, by Cook–Levin, make them
equal. -/
theorem not_PvsNP_of_SH (h : SH) : ¬ PvsNP := fun hP =>
  h.P_ne_NP
    (CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (Inherited.PvsNP_iff_SAT_mem_P.mp hP) encCNF)

/-- **SH implies P ≠ NP**, for Cook's statement. -/
theorem not_CookPvsNP_of_SH (h : SH) : ¬ Cook.PvsNP :=
  fun hC => not_PvsNP_of_SH h (Cook.PvsNP_iff.mpr hC)

/-! ## Hardness magnification for MCSP -/

/-- The magnification hypothesis, word for word the hypothesis of cslib-frontier's
`Cslib.MCSP.P_ne_NP_of_yesSet_hard`: for every `c > 0`, some threshold schedule `s` and arity `n`
make the `2 ^ n`-bit slice of MCSP[s] (`GapMCSP.yesSet s`) need more than
`2 ^ n * c * (n + s n + 1) ^ c` De Morgan gates (every AND, OR, NOT and constant gate counted). -/
def MCSPHard : Prop :=
  ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
    2 ^ n * c * (n + s n + 1) ^ c <
      complexity interpretation (single ((Cslib.GapMCSP.yesSet s).slice (2 ^ n)))

/-- **Magnification implies P ≠ NP**, for our statement. -/
theorem not_PvsNP_of_MCSPHard (h : MCSPHard) : ¬ PvsNP := fun hP =>
  P_ne_NP_of_yesSet_hard h (Inherited.PvsNP_iff_encBits.mp hP)

/-- **Magnification implies P ≠ NP**, for Cook's statement. -/
theorem not_CookPvsNP_of_MCSPHard (h : MCSPHard) : ¬ Cook.PvsNP :=
  fun hC => not_PvsNP_of_MCSPHard h (Cook.PvsNP_iff.mpr hC)

/-- `MCSPHard` with the threshold fixed to cslib-frontier's cubic cutoff
`polynomialRestrictionCutoff 16`, the language of `formula_lower_bound_at_cutoff`. -/
def MCSPHardAtCutoff : Prop :=
  ∀ c > 0, ∃ n : ℕ,
    2 ^ n * c * (n + polynomialRestrictionCutoff 16 n + 1) ^ c <
      complexity interpretation
        (single ((Cslib.GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ n)))

/-- Fixing the threshold to the cubic cutoff gives a stronger hypothesis: `MCSPHardAtCutoff`
implies `MCSPHard`. -/
theorem MCSPHard_of_atCutoff (h : MCSPHardAtCutoff) : MCSPHard := fun c hc =>
  (h c hc).elim fun n hn => ⟨_, n, hn⟩

/-- **The fixed-cutoff hypothesis implies P ≠ NP**, for our statement. -/
theorem not_PvsNP_of_MCSPHardAtCutoff (h : MCSPHardAtCutoff) : ¬ PvsNP :=
  not_PvsNP_of_MCSPHard (MCSPHard_of_atCutoff h)

/-- **The fixed-cutoff hypothesis implies P ≠ NP**, for Cook's statement. -/
theorem not_CookPvsNP_of_MCSPHardAtCutoff (h : MCSPHardAtCutoff) : ¬ Cook.PvsNP :=
  not_CookPvsNP_of_MCSPHard (MCSPHard_of_atCutoff h)

/-- What is known for the same language, unconditionally (cslib-frontier's
`eventually_truthTableLength_pow_four_le_formulaSize_cube`): for all large `m`, De Morgan
formulas deciding the `2 ^ m`-bit slice at the cubic cutoff have `L` leaves with
`(2 ^ m) ^ 4 ≤ 2 ^ 131 * L ^ 3`, an `Ω(N ^ (4/3))` bound for `N = 2 ^ m`. This bound is for
formulas only. `MCSPHardAtCutoff` asks for circuits, which may reuse a gate's value; its bound is
asymptotically smaller, but only for astronomically large `N` (see the module docstring). -/
theorem formula_lower_bound_at_cutoff :
    ∀ᶠ m in atTop, (2 ^ m : ℕ) ^ 4 ≤
      2 ^ 131 * formulaSize
        ((Cslib.GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m)) ^ 3 :=
  eventually_truthTableLength_pow_four_le_formulaSize_cube

/-! ## A sanity check on the magnification hypotheses -/

/-- When the threshold `s n` is at least the circuit size of every function on `n` inputs, the
`2 ^ n`-bit slice of MCSP[s] accepts every truth table and costs at most one gate (a constant).
So such `s` and `n` can never witness `MCSPHard` or `MCSPHardAtCutoff`: a witness needs a
threshold below the largest circuit size of `n`-input functions. -/
theorem complexity_slice_le_one_of_all_yes (s : ℕ → ℕ) (n : ℕ)
    (h : ∀ f : Cslib.BooleanFunction n, complexity interpretation (single f) ≤ s n) :
    complexity interpretation (single ((Cslib.GapMCSP.yesSet s).slice (2 ^ n))) ≤ 1 := by
  have hconst : (Cslib.GapMCSP.yesSet s).slice (2 ^ n) = fun _ => true := by
    funext T
    exact Cslib.GapMCSP.slice_yesSet_eq_true_iff.mpr (h _)
  rw [hconst]
  have := (Synthesis.const (n := 2 ^ n) (s := inputs (2 ^ n)) true).ecomplexity_le
  rw [← natCast_complexity] at this
  exact_mod_cast this

end PNP.Conditional
