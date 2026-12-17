/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Conditional
public import CslibFrontier.Computability.MCSP.Magnification.MergeTree.Locality

/-!
# A locality kill test for MCSP hardness magnification

McKay, Murray and Williams (2019, Theorem 1.4) show how an MCSP lower bound can imply P ≠ NP.
`PNP.Conditional.MCSPHard` gives the hypothesis for ordinary De Morgan circuits in this project.
Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam (2020, Proposition 63 in ECCC TR19-168)
describe the locality barrier: MCSP[s] has small circuits when a few gates may ask an oracle
about short strings of bits. Each such gate counts as one gate, whatever work its answer takes.
For the thresholds used here, cslib-frontier checks the upper bound in `localCircuitClass_MCSP`.

Check every candidate lemma for `MCSPHard` against these circuits. If the key lower-bound
step of an argument for `MCSPHard` also gives the same bound against these oracle circuits,
the argument would prove the false statement `MCSPHardLocal` and cannot be right. The test
rules out that class of arguments. The ordinary `MCSPHard` hypothesis and P vs NP remain open.

* [Chen et al., *Beyond Natural Proofs: Hardness Magnification and Locality*
  (2020)](https://doi.org/10.4230/LIPIcs.ITCS.2020.70)
* [McKay, Murray and Williams, *Weak Lower Bounds on Resource-Bounded Compression Imply
  Strong Separations of Complexity Classes* (2019)](https://doi.org/10.1145/3313276.3316396)
-/

@[expose] public section

namespace PNP.Locality

open Cslib.Circuits Cslib.Circuits.Boolean

/-- The magnification lower bound strengthened to cover every oracle and every circuit within
the stated limits on how many oracle gates it uses, how many bits each reads, and how many are
on any path to the output. The threshold `s n` is at least `n` and at least `2`. -/
def MCSPHardLocal : Prop :=
  ∀ c > 0, ∃ s : ℕ → ℕ, (∀ n, n ≤ s n) ∧ (∀ n, 2 ≤ s n) ∧ ∃ n : ℕ,
    ∀ (O : Language Bool) (E : circuitModel.Device (2 ^ n)),
      circuitModel.queryCount E ≤ 128 * 2 ^ n / s n + 1 →
      circuitModel.QueryArityAtMost E (12 * s n ^ 4) →
      circuitModel.adaptivity E ≤ n / Nat.log 2 (s n) + 1 →
      (∀ x : Fin (2 ^ n) → Bool,
        circuitModel.eval E O x = (Cslib.GapMCSP.yesSet s).slice (2 ^ n) x) →
      2 ^ n * c * (n + s n + 1) ^ c < circuitModel.size E

/-- At `c = 132`, the library supplies a circuit below the claimed lower bound for every
allowed threshold and truth-table length. The circuit answers correctly on every input. -/
theorem not_MCSPHardLocal : ¬ MCSPHardLocal := by
  intro h
  obtain ⟨s, hns, hs, n, hlower⟩ := h 132 (by decide)
  obtain ⟨O, hO⟩ := Cslib.MCSP.localCircuitClass_MCSP hns hs
  obtain ⟨E, hsize, hcount, harity, hadapt, hyes, hno⟩ := hO (2 ^ n)
  simp only [Nat.log_pow Nat.one_lt_two] at hsize hcount harity hadapt
  have heval (x : Fin (2 ^ n) → Bool) :
      circuitModel.eval E O x = (Cslib.GapMCSP.yesSet s).slice (2 ^ n) x := by
    by_cases hx : (Cslib.GapMCSP.yesSet s).slice (2 ^ n) x = true
    · rw [hx]
      exact hyes x (Language.slice_eq_true_iff.mp hx)
    · rw [Bool.eq_false_iff.mpr hx]
      apply hno x
      rw [Cslib.GapMCSP.ofFn_mem_noSet_iff, ← not_le]
      rwa [Cslib.GapMCSP.slice_yesSet_eq_true_iff] at hx
  apply (not_lt_of_ge ?_) (hlower O E hcount harity hadapt heval)
  calc
    circuitModel.size E ≤ 129 * 2 ^ n / s n + 3 := hsize
    _ ≤ 2 ^ n * 132 := by
      have hdiv := Nat.div_le_self (129 * 2 ^ n) (s n)
      have hlength : 0 < (2 ^ n : ℕ) := by positivity
      omega
    _ ≤ 2 ^ n * 132 * (n + s n + 1) ^ 132 := by
      exact Nat.le_mul_of_pos_right _ (by positivity)

/-- A plain De Morgan circuit fits the oracle limits because it uses no oracle gates. Moving it
into the oracle model keeps its output and gate count, so the local lower bound would imply
the ordinary one. -/
theorem MCSPHard_of_MCSPHardLocal : MCSPHardLocal → PNP.Conditional.MCSPHard := by
  intro h c hc
  obtain ⟨s, _, hs, n, hlower⟩ := h c hc
  refine ⟨s, n, ?_⟩
  by_contra! hsmall
  obtain ⟨C, hcomputes, hsize⟩ := complexity_le_iff.mp hsmall
  let O : Language Bool := (∅ : Set (List Bool))
  have hcount : circuitModel.queryCount (C.mapOp toOracle) ≤ 128 * 2 ^ n / s n + 1 := by
    change (C.program.mapOp toOracle).cost OracleOp.queryWeight ≤ _
    simp
  have harity : circuitModel.QueryArityAtMost (C.mapOp toOracle) (12 * s n ^ 4) := by
    have hspos : 0 < s n := lt_of_lt_of_le (by decide) (hs n)
    have hbound : 2 ≤ 12 * s n ^ 4 :=
      (by decide : 2 ≤ 12).trans (Nat.le_mul_of_pos_right _ (by positivity))
    exact Circuit.QueryArityAtMost.of_fanInAtMost (fanInAtMost_mapOp_toOracle C.program hbound)
  have hadapt : circuitModel.adaptivity (C.mapOp toOracle) ≤ n / Nat.log 2 (s n) + 1 := by
    change (C.mapOp toOracle).depthWith OracleOp.queryWeight ≤ _
    rw [depthWith_mapOp_toOracle]
    exact Nat.zero_le _
  have heval (x : Fin (2 ^ n) → Bool) :
      circuitModel.eval (C.mapOp toOracle) O x = (Cslib.GapMCSP.yesSet s).slice (2 ^ n) x := by
    change (C.mapOp toOracle).eval (oracleInterpretation O) x 0 = _
    rw [Circuit.eval_mapOp (I := interpretation)]
    exact congrFun (hcomputes x) 0
  exact (not_lt_of_ge hsize) (hlower O (C.mapOp toOracle) hcount harity hadapt heval)

end PNP.Locality
