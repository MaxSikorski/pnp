/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookMain
public import PNP.Conditional
public import PNP.Locality
public import PNP.GridRung
public import PNP.LimitedReuse
public import PNP.Reductions
public import PNP.Relativization
public import PNP.KarpLipton
public import PNP.Decidable
public import PNP.DegreeRung
public import PNP.MoreReuse
public import PNP.ReuseMass
public import PNP.BlockTail
public import PNP.CutWidth
public import PNP.Hybrid
import PNP.AffineRung

/-!
# Statement guard for the Cook bridge

The headline `PvsNP_iff : PNP.PvsNP ↔ Cook.PvsNP` (`CookMain.lean`) says that our P vs NP
statement is Cook's. It is worth only as much as the definitions on both sides and the statements
it rests on. This file pins all of them, so that if anyone changes a definition or a frozen
statement that the headline rests on, `lake build` (and so CI) fails:

* every frozen statement of bridge steps S5 to S10 (frozen 2026-12-08, before their proofs), and
  the headline itself, restated as an `example` that compiles only while the named theorem still
  has exactly that type (up to definitional equality);
* the full body of every definition the headline rests on, by `rfl`: Cook's machine (the fields
  of `TM` and of `TM.Cfg`, `moveBy`, `initTape`, `init`, `Halted`, `step`, `run`, `Accepts`,
  `lang`, `HaltsWithin`, `RunsInPolyTime`), his `P`, `checkLang`, `NP` and `PvsNP`, his NP as
  written (`checkLangIn`, `NPBroad`), and ours (`InP`, `InNP`, `PClass`, `NPClass`,
  `encodePair`, the encoders of `listBoolEnc` and `pairEnc`, `PvsNP`);
* every statement of `Conditional.lean` (frozen 2026-12-09: SH, and hardness magnification for
  MCSP, each imply P ≠ NP for our statement and Cook's), the full body of each hypothesis (ours,
  `MCSPHard` and `MCSPHardAtCutoff`, and cslib-frontier's `SH` and `polynomialRestrictionCutoff
  16`), and the definitions one layer below them (`DecidableInPowerExpTime`, `GapMCSP.yesSet`
  and the meaning of its slices, `Language.slice`, `single`, the De Morgan gates);
* the full local hypothesis, its refutation, and its implication for `MCSPHard` (`Locality.lean`);
* the grid rung (`GridRung.lean`, frozen 2026-12-09): its two agreement notions, its statements,
  and the bodies of `hcFamily`, `Matrix.hamiltonianCycleSum` and `ComputedWithin` below them;
* limited reuse (`LimitedReuse.lean`, frozen 2026-12-09): the reuse count, its worked example,
  its statements, and `formulaSize` below them;
* polynomial-time reductions (`Reductions.lean`, frozen 2026-12-09): the body of `PolyReducible`
  and every statement about it;
* the empty-oracle and Baker–Gill–Solovay statements (`Relativization.lean`) and the Karp–Lipton
  statements (`KarpLipton.lean`), frozen 2026-12-09;
* decidability of P and NP (`Decidable.lean`, frozen 2026-12-09): its five statements;
* the repeat rung (`DegreeRung.lean`, frozen 2026-12-09), including the bodies of `degreeInterp`,
  `syntacticDegree`, `ComputedWithinDegree` and `AtMostRepeats`, and every theorem statement;
* more reuse (`MoreReuse.lean`): the cubic MCSP slice, both circuit size bounds, and the circuit
  meeting the one-third reuse cap (frozen 2026-12-09), and the circuit with exactly `26 t` reused
  gates (added later, together with its proof);
* reuse mass (`ReuseMass.lean`, frozen 2026-12-09), including the total reads of reused gates,
  both circuit size bounds, and the circuit with exactly `(396 u) ^ 2` reused gates;
* the block tail bound (`BlockTail.lean`, frozen 2026-12-12), including the bodies of `Factors`,
  `ClashBound` and `tailProb`, the four bounds and the four-block example;
* cut width (`CutWidth.lean`, frozen 2026-12-12), including the bodies of `cutSources` and
  `CutWidthLE`, the circuit size bounds and both witness circuits;
* hybrid reuse (`Hybrid.lean`, frozen 2026-12-12), including the body of `lightMass`, the budget,
  both circuit size bounds, the cases with no heavy or no light gates, and both witnesses;
* the depth-three rung (`AffineRung.lean`, frozen 2026-12-15): its ten statements, the bodies of
  `SumOfAffineProducts`, `ringMatrix` and `Approximable`, and below them `genericMatrix`,
  `modGate`, `lowDegree`, `monomial`, `bitVal` and `weight`.

Not pinned here: other definitions from Mathlib and cslib-frontier (Mathlib's machines, cslib's P
and NP, `encList`, `encFinite`, `DecidableInTimeO`, `encCNF`, circuit size itself);
`lake-manifest.json` fixes their versions, and a bump of it needs a re-audit of them. To
change a pinned definition or statement on purpose, change its pin in the same commit and explain
why. This file adds no theorems. Nothing here says anything about
whether P equals NP.
-/

open Turing Turing.MultiTapeTM Cslib.Encoding Cslib.Turing

namespace PNP.Cook.Contract

/-! ## The frozen statements -/

-- S5
example : ∀ {S : Type} [Finite S] {L : Language S},
    (L : Set (List S)) ∈ Cslib.Complexity.P (encList (encFinite S)) →
    ∃ (Symbol : Type) (_ : Inhabited Symbol) (_ : Fintype Symbol) (tm : SingleTapeTM Symbol)
      (ι : S → Symbol) (yes : Symbol) (T : ℕ → ℕ),
      Function.Injective ι ∧ Cslib.PolynomiallyBounded T ∧ tm.DecidesByHeadInTime ι L yes T :=
  @PNP.Cook.exists_singleTape_of_mem_cslibP

-- S6
example : ∀ {S Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (tm : SingleTapeTM Symbol)
    {ι : S → Symbol}, Function.Injective ι → ∀ {L : Language S} {yes : Symbol} {T : ℕ → ℕ},
    Cslib.PolynomiallyBounded T → tm.DecidesByHeadInTime ι L yes T → L ∈ PNP.Cook.P S :=
  @PNP.Cook.mem_P_of_decidesByHeadInTime

-- S7
example : ∀ (S : Type) [Finite S] (L : Language S),
    L ∈ PNP.Cook.P S ↔ (L : Set (List S)) ∈ Cslib.Complexity.P (encList (encFinite S)) :=
  @PNP.Cook.mem_P_iff_cslib
example : PNP.PClass = PNP.Cook.P Bool := PNP.Cook.PClass_eq

-- S7b: the definitions, word for word up to definitional equality
example : @PNP.Cook.checkLangIn = fun {S S₁ A : Type} (ι : S → A) (ι₁ : S₁ → A) (sep : A)
    (R : List S → List S₁ → Prop) =>
    ({u | ∃ w y, R w y ∧ u = w.map ι ++ sep :: y.map ι₁} : Language A) := rfl
example : PNP.Cook.NPBroad = fun (S : Type) =>
    {L : Language S | ∃ (S₁ A : Type) (_ : Finite S₁) (ι : S ↪ A) (ι₁ : S₁ ↪ A) (sep : A)
      (R : List S → List S₁ → Prop) (k : ℕ),
    sep ∉ Set.range ι ∧ (∀ a : A, a ∈ Set.range ι ∨ a ∈ Set.range ι₁ ∨ a = sep) ∧
    PNP.Cook.checkLangIn ι ι₁ sep R ∈ PNP.Cook.P A ∧
    ∀ w, w ∈ L ↔ ∃ y : List S₁, y.length ≤ w.length ^ k ∧ R w y} := rfl
example : ∀ (S : Type) [Finite S], PNP.Cook.NP S = PNP.Cook.NPBroad S :=
  @PNP.Cook.NP_eq_NPBroad

-- S8, S9
example : ∀ (S : Type) [Finite S] (L : Language S), L ∈ PNP.Cook.NP S →
    (L : Set (List S)) ∈ Cslib.Complexity.NP (encList (encFinite S)) :=
  @PNP.Cook.NP_subset_cslibNP
example : ∀ (S : Type) [Finite S] (L : Language S),
    (L : Set (List S)) ∈ Cslib.Complexity.NP (encList (encFinite S)) → L ∈ PNP.Cook.NP S :=
  @PNP.Cook.cslibNP_subset_NP

-- S10
example : ∀ (S : Type) [Finite S] (L : Language S),
    L ∈ PNP.Cook.NP S ↔ (L : Set (List S)) ∈ Cslib.Complexity.NP (encList (encFinite S)) :=
  @PNP.Cook.mem_NP_iff_cslib
example : PNP.NPClass = PNP.Cook.NP Bool := PNP.Cook.NPClass_eq
example : PNP.PvsNP ↔ PNP.Cook.PvsNP := PNP.Cook.PvsNP_iff
example : PNP.PvsNP ↔ ∀ (S : Type) [Finite S], PNP.Cook.P S = PNP.Cook.NPBroad S :=
  PNP.Cook.PvsNP_iff_broad

-- Cook's own definitions (Cook.lean, unchanged since 2026-12-05) and ours (Basic.lean)
example : PNP.Cook.PvsNP = ∀ (S : Type) [Finite S], PNP.Cook.P S = PNP.Cook.NP S := rfl
example : PNP.PvsNP = (PNP.PClass = PNP.NPClass) := rfl

/-! ## Cook's definitions (`Cook.lean`), body by body -/

-- The machine: every field and its type, via the constructor (`_q₀` is the start state; the
-- underscore only tells the unused-variable linter that the rest of the type does not mention it).
example : ∀ {S : Type} (Γ : Type) [Fintype Γ] [DecidableEq Γ] (blank : Γ) (input : S ↪ Γ),
    (∀ a, input a ≠ blank) → ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (_q₀ accept reject : Q),
    accept ≠ reject → (Q → Γ → Q × Γ × Turing.Dir) → TM S := @TM.mk

-- A configuration: state, head position, tape.
example : ∀ {S : Type} (M : TM S), M.Q → ℤ → (ℤ → M.Γ) → M.Cfg := @TM.Cfg.mk

example : moveBy .left = -1 := rfl
example : moveBy .right = 1 := rfl

example : @TM.initTape = fun {S : Type} (M : TM S) (w : List S) (i : ℤ) =>
    if 0 ≤ i then ((w.map M.input)[i.toNat]?).getD M.blank else M.blank := rfl
example : @TM.init = fun {S : Type} (M : TM S) (w : List S) =>
    (⟨M.q₀, 0, M.initTape w⟩ : M.Cfg) := rfl
example : @TM.Halted = fun {S : Type} (M : TM S) (c : M.Cfg) =>
    c.q = M.accept ∨ c.q = M.reject := rfl
example : @TM.step = fun {S : Type} (M : TM S) (c : M.Cfg) =>
    if M.Halted c then c else
      let r := M.δ c.q (c.tape c.pos)
      (⟨r.1, c.pos + moveBy r.2.2, Function.update c.tape c.pos r.2.1⟩ : M.Cfg) := rfl
example : @TM.run = fun {S : Type} (M : TM S) (w : List S) (t : ℕ) =>
    M.step^[t] (M.init w) := rfl
example : @TM.Accepts = fun {S : Type} (M : TM S) (w : List S) =>
    ∃ t, (M.run w t).q = M.accept := rfl
example : @TM.lang = fun {S : Type} (M : TM S) =>
    ({w | ∃ t, (M.run w t).q = M.accept} : Language S) := rfl
example : @TM.HaltsWithin = fun {S : Type} (M : TM S) (w : List S) (t : ℕ) =>
    ∃ t' ≤ t, M.Halted (M.run w t') := rfl
example : @TM.RunsInPolyTime = fun {S : Type} (M : TM S) =>
    ∃ k : ℕ, ∀ w : List S, ∃ t' ≤ w.length ^ k + k, M.Halted (M.run w t') := rfl
example : P = fun (S : Type) => {L : Language S | ∃ M : TM S, M.RunsInPolyTime ∧ M.lang = L} :=
  rfl
example : @checkLang = fun {S S₁ : Type} (R : List S → List S₁ → Prop) =>
    ({u | ∃ w y, R w y ∧ u = w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)} :
      Language (Option (S ⊕ S₁))) := rfl
example : NP = fun (S : Type) => {L : Language S | ∃ (S₁ : Type) (_ : Finite S₁)
    (R : List S → List S₁ → Prop) (k : ℕ), checkLang R ∈ P (Option (S ⊕ S₁)) ∧
    ∀ w, w ∈ L ↔ ∃ y : List S₁, y.length ≤ w.length ^ k ∧ R w y} := rfl

/-! ## Our definitions (`Basic.lean`), body by body -/

example : PNP.InP = fun (L : Language Bool) => ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime PNP.listBoolEnc.encode
      Computability.encodingBoolBool.encode f) ∧ ∀ x, x ∈ L ↔ f x = true := rfl
example : PNP.InNP = fun (L : Language Bool) =>
    ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
      Nonempty (Turing.TM2ComputableInPolyTime PNP.pairEnc.encode
        Computability.encodingBoolBool.encode V) ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true := rfl
example : PNP.PClass = {L | PNP.InP L} := rfl
example : PNP.NPClass = {L | PNP.InNP L} := rfl
example : PNP.encodePair = fun (p : List Bool × List Bool) =>
    p.1.map some ++ none :: p.2.map some := rfl
example : PNP.listBoolEnc.encode = id := rfl
example : PNP.pairEnc.encode = PNP.encodePair := rfl

/-! ## The conditional statements (`Conditional.lean`, frozen 2026-12-09) and their hypotheses -/

example : Cslib.Complexity.SH → ¬ PNP.PvsNP := PNP.Conditional.not_PvsNP_of_SH
example : Cslib.Complexity.SH → ¬ PNP.Cook.PvsNP := PNP.Conditional.not_CookPvsNP_of_SH
example : PNP.Conditional.MCSPHard → ¬ PNP.PvsNP := PNP.Conditional.not_PvsNP_of_MCSPHard
example : PNP.Conditional.MCSPHard → ¬ PNP.Cook.PvsNP :=
  PNP.Conditional.not_CookPvsNP_of_MCSPHard
example : PNP.Conditional.MCSPHardAtCutoff → ¬ PNP.PvsNP :=
  PNP.Conditional.not_PvsNP_of_MCSPHardAtCutoff
example : PNP.Conditional.MCSPHardAtCutoff → ¬ PNP.Cook.PvsNP :=
  PNP.Conditional.not_CookPvsNP_of_MCSPHardAtCutoff
example : ∀ᶠ m in Filter.atTop, (2 ^ m : ℕ) ^ 4 ≤ 2 ^ 131 * Cslib.Circuits.Boolean.formulaSize
    ((Cslib.GapMCSP.yesSet (Cslib.MCSP.polynomialRestrictionCutoff 16)).slice (2 ^ m)) ^ 3 :=
  PNP.Conditional.formula_lower_bound_at_cutoff
example : ∀ (s : ℕ → ℕ) (n : ℕ), (∀ f : Cslib.BooleanFunction n,
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (Cslib.Circuits.single f)
        ≤ s n) →
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single ((Cslib.GapMCSP.yesSet s).slice (2 ^ n))) ≤ 1 :=
  PNP.Conditional.complexity_slice_le_one_of_all_yes

-- The hypotheses in full, and the definitions one layer below them: the conditional statements
-- mean only what these bodies say, so a cslib-frontier bump that changes one fails the build.
-- Deeper definitions are fixed only by `lake-manifest.json` and need a re-audit on any bump:
-- the machine model and `DecidableInTimeO`, `SAT`, the CNF encoding `encCNF`, `CNF.numVars`,
-- `CNF.vars`, `truthTableLanguage`, `truthTable`, circuit evaluation and `complexity` (the least
-- size of a circuit computing the function).
example : Cslib.Complexity.SH = ∀ p : ℝ, 0 < p → p < 1 →
    ¬ Cslib.Complexity.DecidableInPowerExpTime Cslib.Complexity.SAT Cslib.Complexity.encCNF
      (fun φ => φ.numVars + φ.length + φ.vars.length) p := rfl
example : PNP.Conditional.MCSPHard = ∀ c > 0, ∃ (s : ℕ → ℕ) (n : ℕ),
    2 ^ n * c * (n + s n + 1) ^ c < Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single ((Cslib.GapMCSP.yesSet s).slice (2 ^ n))) := rfl
example : PNP.Conditional.MCSPHardAtCutoff = ∀ c > 0, ∃ n : ℕ,
    2 ^ n * c * (n + Cslib.MCSP.polynomialRestrictionCutoff 16 n + 1) ^ c <
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (Cslib.Circuits.single
        ((Cslib.GapMCSP.yesSet (Cslib.MCSP.polynomialRestrictionCutoff 16)).slice (2 ^ n))) := rfl
example : Cslib.MCSP.polynomialRestrictionCutoff 16 =
    fun m => 1 + m * (2 * (m + 2 ^ (3 * 16) * (13 * m ^ 2 + 8 * m)) + 8 * 16 + 6) := rfl
example : @Cslib.Complexity.DecidableInPowerExpTime = fun {α : Type} (A : Set α)
    (enc : α ↪ List Bool) (μ : α → ℕ) (p : ℝ) => ∃ C e : ℕ,
      Cslib.Complexity.DecidableInTimeO A enc
        fun a => (2 : ℝ) ^ (C * (μ a + 1 : ℝ) ^ p) * ((enc a).length + 1) ^ e := rfl
example : Cslib.GapMCSP.yesSet = fun s₁ => Cslib.Circuits.Boolean.truthTableLanguage
    fun n => {f | Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single f) ≤ s₁ n} := rfl
example : ∀ (s₁ : ℕ → ℕ) (n : ℕ) (T : Cslib.BitString (2 ^ n)),
    (Cslib.GapMCSP.yesSet s₁).slice (2 ^ n) T = true ↔
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single ((Cslib.MCSP.truthTable n).symm T)) ≤ s₁ n :=
  fun _ _ _ => Cslib.GapMCSP.slice_yesSet_eq_true_iff
example : @Language.slice = fun {α : Type _} (L : Language α) (n : ℕ) =>
    open scoped Classical in fun (x : Fin n → α) => decide (List.ofFn x ∈ L) := rfl
example : @Cslib.Circuits.single = fun {inputCount : ℕ} {U : Type _}
    (f : (Fin inputCount → U) → U) (x : Fin inputCount → U) (_ : Fin 1) => f x := rfl
example (x : Fin 2 → Bool) : Cslib.Circuits.Boolean.interpretation .and x = (x 0 && x 1) := rfl
example (x : Fin 2 → Bool) : Cslib.Circuits.Boolean.interpretation .or x = (x 0 || x 1) := rfl
example (x : Fin 1 → Bool) : Cslib.Circuits.Boolean.interpretation .not x = !x 0 := rfl
example (b : Bool) (x : Fin 0 → Bool) :
    Cslib.Circuits.Boolean.interpretation (.const b) x = b := rfl

/-! ## The locality kill test (`Locality.lean`, frozen 2026-12-09) -/

open Cslib.Circuits.Boolean in
example : PNP.Locality.MCSPHardLocal =
    ∀ c > 0, ∃ s : ℕ → ℕ, (∀ n, n ≤ s n) ∧ (∀ n, 2 ≤ s n) ∧ ∃ n : ℕ,
      ∀ (O : Language Bool) (E : circuitModel.Device (2 ^ n)),
        circuitModel.queryCount E ≤ 128 * 2 ^ n / s n + 1 →
        circuitModel.QueryArityAtMost E (12 * s n ^ 4) →
        circuitModel.adaptivity E ≤ n / Nat.log 2 (s n) + 1 →
        (∀ x : Fin (2 ^ n) → Bool,
          circuitModel.eval E O x = (Cslib.GapMCSP.yesSet s).slice (2 ^ n) x) →
        2 ^ n * c * (n + s n + 1) ^ c < circuitModel.size E := rfl
example : ¬ PNP.Locality.MCSPHardLocal := PNP.Locality.not_MCSPHardLocal
example : PNP.Locality.MCSPHardLocal → PNP.Conditional.MCSPHard :=
  PNP.Locality.MCSPHard_of_MCSPHardLocal

/-! ## The grid rung (`GridRung.lean`, frozen 2026-12-09) -/

section GridRung

open MvPolynomial Cslib.Circuits.Arithmetic

example {R : Type} [CommSemiring R] {σ : Type} (S : Finset R) (Q P : MvPolynomial σ R) :
    PNP.GridRung.AgreesOnGrid S Q P = ∀ x : σ → R, (∀ i, x i ∈ S) → eval x Q = eval x P := rfl
example {R : Type} [CommSemiring R] {σ : Type} (Q P : MvPolynomial σ R) :
    PNP.GridRung.AgreesOnZeroOne Q P =
      ∀ x : σ → R, (∀ i, x i = 0 ∨ x i = 1) → eval x Q = eval x P := rfl
example : ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
    ∀ (F : Type) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ S : Finset F, 2 ≤ S.card →
      ∀ Q : MvPolynomial (Fin (m * m)) F, (∀ i, Q.degreeOf i < S.card) →
        PNP.GridRung.AgreesOnGrid S Q ((hcFamily F).poly m) → ∀ s : ℕ, ComputedWithin Q s →
          (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s :=
  PNP.GridRung.size_gt_of_agreesOnGrid.{0}
example : ∀ p : ℕ, (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
    ∀ (F : Type) [Field F] [CharP F p], ∀ m ≥ m₀,
      ∀ Q : MvPolynomial (Fin (m * m)) F, (∀ i, Q.degreeOf i ≤ 1) →
        PNP.GridRung.AgreesOnZeroOne Q ((hcFamily F).poly m) → ∀ s : ℕ, ComputedWithin Q s →
          (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s :=
  PNP.GridRung.size_gt_of_agreesOnZeroOne.{0}
example {F : Type} [Field F] (m : ℕ) (S : Finset F) (hS : 2 ≤ S.card) :
    (∀ i, ((hcFamily F).poly m).degreeOf i < S.card) ∧
      PNP.GridRung.AgreesOnGrid S ((hcFamily F).poly m) ((hcFamily F).poly m) ∧
      ∃ s, ComputedWithin ((hcFamily F).poly m) s :=
  PNP.GridRung.hc_meets_hypotheses m S hS
example {K : Type} [CommRing K] [Nontrivial K] (m : ℕ) (hm : 0 < m) :
    ∃ Q : MvPolynomial (Fin (m * m)) K, PNP.GridRung.AgreesOnZeroOne Q ((hcFamily K).poly m) ∧
      Q ≠ (hcFamily K).poly m :=
  PNP.GridRung.exists_agreesOnZeroOne_ne m hm
example {K : Type} [CommSemiring K] (m : ℕ) (i : Fin (m * m)) :
    ((hcFamily K).poly m).degreeOf i ≤ 1 :=
  PNP.GridRung.degreeOf_hc_le_one m i
example {R : Type} [CommRing R] [IsDomain R] {σ : Type} [Finite σ] {S : Finset R}
    {Q P : MvPolynomial σ R} (hQ : ∀ i, Q.degreeOf i < S.card) (hP : ∀ i, P.degreeOf i < S.card)
    (h : PNP.GridRung.AgreesOnGrid S Q P) : Q = P :=
  PNP.GridRung.eq_of_agreesOnGrid hQ hP h
-- one layer below: the Hamiltonian cycle family, its sum, and circuit size for polynomials
example (K : Type) [CommSemiring K] (m : ℕ) :
    (hcFamily K).poly m = (genericMatrix K m).hamiltonianCycleSum := rfl
open Classical in
example {ι R : Type} [Fintype ι] [DecidableEq ι] [CommSemiring R] (M : Matrix ι ι R) :
    M.hamiltonianCycleSum = ∑ σ : Equiv.Perm ι with σ.IsCycleOn Set.univ, ∏ i, M i (σ i) := rfl
example {σ K : Type} [CommSemiring K] (P : MvPolynomial σ K) (s : ℕ) :
    ComputedWithin P s = ∃ (n : ℕ) (x : Fin n → σ)
      (c : Cslib.Circuits.Circuit (Cslib.Circuits.arithSignature K) n 1),
        n + c.size ≤ s ∧ rename x (c.polynomial 0) = P := rfl

end GridRung
/-! ## Limited reuse (`LimitedReuse.lean`, frozen 2026-12-09) -/

section LimitedReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter

example {σ : Signature.{0}} {n m : ℕ} (c : Circuit σ n m) (w : Wire n c.size) :
    PNP.LimitedReuse.readCount c w =
      (∑ g : Fin c.size, (Finset.univ.filter fun a => (c.program.lines g).wires a = w).card) +
        (Finset.univ.filter fun o => c.outputs o = w).card := rfl
example {σ : Signature.{0}} {n m : ℕ} (c : Circuit σ n m) :
    PNP.LimitedReuse.reusedGates c =
      Finset.univ.filter fun g => 2 ≤ PNP.LimitedReuse.readCount c (.gate g) := rfl
example : PNP.LimitedReuse.exampleCircuit =
    { size := 2
      program := (Program.empty.gate ⟨Boolean.Op.not, ![Wire.input 0]⟩).gate
        ⟨Boolean.Op.and, ![Wire.gate 0, Wire.gate 0]⟩
      outputs := ![Wire.gate 0] } := rfl
example :
    PNP.LimitedReuse.readCount PNP.LimitedReuse.exampleCircuit (.gate ⟨0, by decide⟩) = 3 ∧
      PNP.LimitedReuse.readCount PNP.LimitedReuse.exampleCircuit (.gate ⟨1, by decide⟩) = 0 ∧
      PNP.LimitedReuse.reusedGates PNP.LimitedReuse.exampleCircuit = {⟨0, by decide⟩} :=
  PNP.LimitedReuse.readCount_example
example {σ : Signature.{0}} {n : ℕ} (F : Formula σ n) :
    PNP.LimitedReuse.reusedGates F.toCircuit = ∅ :=
  PNP.LimitedReuse.reusedGates_toCircuit F
example {n : ℕ} {f : BooleanFunction n} {c : Circuit signature n 1}
    (hc : c.Computes interpretation (single f)) :
    formulaSize f ≤ 2 ^ (PNP.LimitedReuse.reusedGates c).card * (2 * c.size + 1) :=
  PNP.LimitedReuse.formulaSize_le_of_reusedGates hc
example {N L b T : ℕ} (hN : 0 < N) (h4 : N ^ 4 ≤ 2 ^ 131 * L ^ 3) (hL : L ≤ 2 ^ b * T)
    (hb : 2 ^ (6 * b) ≤ N) : N ^ 7 ≤ 2 ^ 262 * T ^ 6 :=
  PNP.LimitedReuse.pow_seven_le_of_bounds hN h4 hL hb
example : ∀ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
    c.Computes interpretation
        (single ((Cslib.GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m))) →
      6 * (PNP.LimitedReuse.reusedGates c).card ≤ m →
        (2 ^ m : ℕ) ^ 7 ≤ 2 ^ 262 * (2 * c.size + 1) ^ 6 :=
  PNP.LimitedReuse.pow_seven_le_of_reusedGates
-- one layer below: formula size is the least leaf count of a De Morgan formula
example {n : ℕ} (f : BooleanFunction n) :
    formulaSize f =
      sInf {L | ∃ F : Formula signature n, F.Computes interpretation f ∧ F.leafSize = L} := rfl

end LimitedReuse

/-! ## Polynomial-time reductions (`Reductions.lean`, frozen 2026-12-09) -/

example : PNP.Reductions.PolyReducible = fun (L L' : Language Bool) =>
    ∃ f : List Bool → List Bool,
      Nonempty (Turing.TM2ComputableInPolyTime PNP.listBoolEnc.encode PNP.listBoolEnc.encode f) ∧
      ∀ x, x ∈ L ↔ f x ∈ L' := rfl
example {L L' : Language Bool} : PNP.Reductions.PolyReducible L L' ↔
    Cslib.Complexity.PolyTimeReducible PNP.CslibBridge.encId PNP.CslibBridge.encId L L' :=
  PNP.Reductions.polyReducible_iff_cslib
example (L : Language Bool) : PNP.Reductions.PolyReducible L L :=
  PNP.Reductions.PolyReducible.refl L
example {L₁ L₂ L₃ : Language Bool} (h₁ : PNP.Reductions.PolyReducible L₁ L₂)
    (h₂ : PNP.Reductions.PolyReducible L₂ L₃) : PNP.Reductions.PolyReducible L₁ L₃ :=
  PNP.Reductions.PolyReducible.trans h₁ h₂
example {L L' : Language Bool} (h : PNP.Reductions.PolyReducible L L') :
    PNP.Reductions.PolyReducible Lᶜ L'ᶜ := PNP.Reductions.PolyReducible.compl h
example {L L' : Language Bool} (h : PNP.Reductions.PolyReducible L L') (hL' : L' ∈ PNP.PClass) :
    L ∈ PNP.PClass := PNP.Reductions.mem_PClass_of_polyReducible h hL'
example {L L' : Language Bool} (h : PNP.Reductions.PolyReducible L L') (hL' : L' ∈ PNP.NPClass) :
    L ∈ PNP.NPClass := PNP.Reductions.mem_NPClass_of_polyReducible h hL'
example : ¬ PNP.Reductions.PolyReducible (Set.univ : Language Bool) (∅ : Set (List Bool)) :=
  PNP.Reductions.not_polyReducible_univ_empty
/-! ## Relativization and Karp–Lipton (`Relativization.lean` and `KarpLipton.lean`) -/

example : PNP.PClass = Cslib.Complexity.PWithOracle (∅ : Set (List Bool)) PNP.CslibBridge.encId :=
  PNP.Relativization.PClass_eq_PWithOracle_empty
example : PNP.NPClass = Cslib.Complexity.NPWithOracle (∅ : Set (List Bool)) PNP.CslibBridge.encId :=
  PNP.Relativization.NPClass_eq_NPWithOracle_empty
example : PNP.PvsNP ↔
    Cslib.Complexity.PWithOracle (∅ : Set (List Bool)) PNP.CslibBridge.encId =
      Cslib.Complexity.NPWithOracle (∅ : Set (List Bool)) PNP.CslibBridge.encId :=
  PNP.Relativization.PvsNP_iff_empty_oracle
example :
    (∃ A : Set (List Bool), Cslib.Complexity.PWithOracle A PNP.CslibBridge.encId =
        Cslib.Complexity.NPWithOracle A PNP.CslibBridge.encId) ∧
      ∃ B : Set (List Bool), Cslib.Complexity.PWithOracle B PNP.CslibBridge.encId ≠
        Cslib.Complexity.NPWithOracle B PNP.CslibBridge.encId :=
  PNP.Relativization.baker_gill_solovay
example (h : PNP.NPClass ⊆ Cslib.Circuits.Boolean.PPolyOn PNP.CslibBridge.encId)
    {α : Type} (enc : α ↪ List Bool) : Cslib.Complexity.PH enc = Cslib.Complexity.SigmaP 2 enc :=
  PNP.KarpLipton.PH_eq_SigmaP_two_of_NPClass_subset_PPoly h enc
example : PNP.PClass ⊆ Cslib.Circuits.Boolean.PPolyOn PNP.CslibBridge.encId :=
  PNP.KarpLipton.PClass_subset_PPoly
example (h : PNP.Conditional.MCSPHard) :
    ¬ PNP.NPClass ⊆ Cslib.Circuits.Boolean.PPolyOn PNP.CslibBridge.encId :=
  PNP.KarpLipton.not_NPClass_subset_PPoly_of_MCSPHard h
/-! ## Decidability of P and NP (`Decidable.lean`, frozen 2026-12-09) -/

example {L : Language Bool} (hL : L ∈ PClass) : ComputablePred (· ∈ L) :=
  PNP.Decidable.computablePred_of_mem_PClass hL
example {L : Language Bool} (hL : L ∈ NPClass) : ComputablePred (· ∈ L) :=
  PNP.Decidable.computablePred_of_mem_NPClass hL
example : ∃ L : Language Bool, ¬ ComputablePred (· ∈ L) :=
  PNP.Decidable.exists_not_computablePred
example {L : Language Bool} (hL : L ∈ PClass) : PrimrecPred (· ∈ L) :=
  PNP.Decidable.primrecPred_of_mem_PClass hL
example {L : Language Bool} (hL : L ∈ NPClass) : PrimrecPred (· ∈ L) :=
  PNP.Decidable.primrecPred_of_mem_NPClass hL

/-! ## The repeat rung (`DegreeRung.lean`, frozen 2026-12-09) -/

section DegreeRung

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic PNP.DegreeRung

universe u v

example (F : Type u) : degreeInterp F = fun
    | .add, x => max (x 0) (x 1)
    | .mul, x => x 0 + x 1
    | .const _, _ => 0 := by
  funext op x
  cases op <;> rfl
example {F : Type u} {n k : ℕ} (c : Circuit (arithSignature F) n k) (j : Fin k) :
    syntacticDegree c j = c.eval (degreeInterp F) (fun _ => 1) j := rfl
example {F : Type u} {σ : Type v} [CommSemiring F] (Q : MvPolynomial σ F) (s D : ℕ) :
    ComputedWithinDegree Q s D = ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature F) n 1),
      n + c.size ≤ s ∧ syntacticDegree c 0 ≤ D ∧ rename x (c.polynomial 0) = Q := rfl
example {F : Type u} {σ : Type v} [CommSemiring F] (k : ℕ) (Q : MvPolynomial σ F) :
    AtMostRepeats k Q = ∀ a ∈ Q.support, {i ∈ a.support | 2 ≤ a i}.card ≤ k := rfl

example {F : Type u} [CommSemiring F] {n k : ℕ} (c : Circuit (arithSignature F) n k) (j : Fin k) :
    (c.polynomial j).totalDegree ≤ syntacticDegree c j :=
  totalDegree_polynomial_le_syntacticDegree c j
example {F : Type u} {σ : Type v} [CommSemiring F] {Q : MvPolynomial σ F} {s D : ℕ}
    (h : ComputedWithinDegree Q s D) : ComputedWithin Q s := h.computedWithin
example {F : Type u} {σ : Type v} [CommSemiring F] {Q : MvPolynomial σ F} {s D : ℕ}
    (h : ComputedWithinDegree Q s D) : Q.totalDegree ≤ D := h.totalDegree_le
example {F : Type u} {σ : Type v} [CommSemiring F] {Q : MvPolynomial σ F}
    (hQ : ∀ i, Q.degreeOf i ≤ 1) : AtMostRepeats 0 Q := atMostRepeats_zero_of_degreeOf_le_one hQ
example : ∃ c : ℕ, ∀ {F : Type u} [Field F] {σ : Type v} [Fintype σ] [DecidableEq σ]
    (k : ℕ) (Q P : MvPolynomial σ F) (s : ℕ),
    AtMostRepeats k Q → (∀ i, P.degreeOf i ≤ 1) → PNP.GridRung.AgreesOnZeroOne Q P →
    ComputedWithin Q s → ComputedWithin P ((c * (Fintype.card σ + 1)) ^ k * (s + 1)) :=
  computedWithin_of_atMostRepeats.{u, v}
example : ∃ c : ℕ, ∀ (p : ℕ), (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ (k : ℕ) (Q : MvPolynomial (Fin (m * m)) F)
      (s : ℕ), AtMostRepeats k Q → PNP.GridRung.AgreesOnZeroOne Q ((hcFamily F).poly m) →
      ComputedWithin Q s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          (((c * (m * m + 1)) ^ k * (s + 1) : ℕ) : ℝ) :=
  size_gt_of_atMostRepeats.{u}
example (F : Type u) [Field F] (m : ℕ) (hm : 2 ≤ m) :
    ∃ Q : MvPolynomial (Fin (m * m)) F, AtMostRepeats 1 Q ∧
      PNP.GridRung.AgreesOnZeroOne Q ((hcFamily F).poly m) ∧ (∃ i, 1 < Q.degreeOf i) ∧
      ∃ s, ComputedWithinDegree Q s m :=
  exists_atMostRepeats_one_beyond_gridRung F m hm

end DegreeRung

/-! ## Depth-three rung (`AffineRung.lean`, frozen 2026-12-15) -/

section AffineRung

open MvPolynomial Cslib Cslib.BitString Cslib.Circuits.Arithmetic Cslib.Circuits.Boolean
open PNP.AffineRung

example {σ : Type} (Q : MvPolynomial σ (ZMod 2)) (s : ℕ) :
    SumOfAffineProducts Q s =
      ∃ k ≤ s, ∃ d : Fin k → ℕ, ∃ f : ∀ j, Fin (d j) → MvPolynomial σ (ZMod 2),
        (∀ j i, (f j i).totalDegree ≤ 1) ∧ Q = ∑ j, ∏ i, f j i := rfl
example (n : ℕ) : ringMatrix n =
    Matrix.of fun u v =>
      if v.1 = finRotate n u.1 then
        if v.2 = u.2 then 1 + X u.1 else if v.2 = u.2 + 1 then X u.1 else 0
      else 0 := rfl
open Classical in
example {n : ℕ} (f : BitString n → AlgebraicClosure (ZMod 2)) (ℓ s : ℕ) :
    Approximable f ℓ s = ∃ A ∈ lowDegree (AlgebraicClosure (ZMod 2)) (Fin n) ℓ,
      (Finset.univ.filter fun x => A x ≠ f x).card * 2 ^ ℓ ≤ s * 2 ^ n := rfl

example : ∀ {n : ℕ}, 1 ≤ n → ∀ x : BitString n,
    eval (bitVal (ZMod 2) ∘ x) (ringMatrix n).hamiltonianCycleSum =
      bitVal (ZMod 2) (modGate 3 n x) :=
  @PNP.AffineRung.eval_ringMatrix
example : ∀ {n m : ℕ}, 1 ≤ n → 3 * n ≤ m →
    ∃ g : Fin (m * m) → MvPolynomial (Fin n) (ZMod 2),
      (∀ i, (g i).totalDegree ≤ 1) ∧
      aeval g ((hcFamily (ZMod 2)).poly m) = (ringMatrix n).hamiltonianCycleSum :=
  @PNP.AffineRung.pad_ringMatrix
example : ∀ {n d ℓ : ℕ}, 1 ≤ ℓ → ∀ f : Fin d → MvPolynomial (Fin n) (ZMod 2),
    (∀ i, (f i).totalDegree ≤ 1) →
    Approximable (fun x : BitString n =>
      algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))
        (eval (bitVal (ZMod 2) ∘ x) (∏ i, f i))) ℓ 1 :=
  @PNP.AffineRung.approx_product
example : ∀ {n k ℓ s : ℕ}, k ≤ s → ∀ f : Fin k → BitString n → AlgebraicClosure (ZMod 2),
    (∀ j, Approximable (f j) ℓ 1) → Approximable (∑ j, f j) ℓ s :=
  @PNP.AffineRung.approx_sum
example : ∀ {n ℓ s : ℕ} {ω : AlgebraicClosure (ZMod 2)}, IsPrimitiveRoot ω 3 →
    (∀ b : Bool, Approximable (fun x : BitString n =>
      bitVal (AlgebraicClosure (ZMod 2)) (modGate 3 (n + 1) (Fin.snoc x b))) ℓ s) →
    Approximable (fun x : BitString n => ω ^ weight x) ℓ (2 * s) :=
  @PNP.AffineRung.approx_phase
example : ∀ {n ℓ s : ℕ}, 100 * (ℓ + 1) ^ 2 ≤ n + 1 →
    ∀ {ω : AlgebraicClosure (ZMod 2)}, IsPrimitiveRoot ω 3 →
    Approximable (fun x : BitString n => ω ^ weight x) ℓ (2 * s) → 2 ^ ℓ ≤ 5 * s :=
  @PNP.AffineRung.phase_count
example : ∀ {m s ℓ : ℕ}, 1 ≤ ℓ → 300 * (ℓ + 1) ^ 2 ≤ m →
    ∀ Q : MvPolynomial (Fin (m * m)) (ZMod 2),
      PNP.GridRung.AgreesOnZeroOne Q ((hcFamily (ZMod 2)).poly m) →
      SumOfAffineProducts Q s → 2 ^ ℓ ≤ 5 * s :=
  @PNP.AffineRung.summands_lower_bound
example : ∀ {m s ℓ : ℕ}, 1 ≤ ℓ → 300 * (ℓ + 1) ^ 2 ≤ m → 5 * s < 2 ^ ℓ →
    ¬ ∃ Q : MvPolynomial (Fin (m * m)) (ZMod 2),
      PNP.GridRung.AgreesOnZeroOne Q ((hcFamily (ZMod 2)).poly m) ∧ SumOfAffineProducts Q s :=
  @PNP.AffineRung.no_short_affine_sum
example : ∀ m : ℕ, 1 ≤ m →
    PNP.GridRung.AgreesOnZeroOne ((hcFamily (ZMod 2)).poly m) ((hcFamily (ZMod 2)).poly m) ∧
      SumOfAffineProducts ((hcFamily (ZMod 2)).poly m) (Nat.factorial (m - 1)) :=
  PNP.AffineRung.hc_meets_hypotheses
example : ¬ ∃ Q : MvPolynomial (Fin (4800 * 4800)) (ZMod 2),
    PNP.GridRung.AgreesOnZeroOne Q ((hcFamily (ZMod 2)).poly 4800) ∧ SumOfAffineProducts Q 1 :=
  PNP.AffineRung.no_one_product

-- The grid rung already pins hcFamily, hamiltonianCycleSum and AgreesOnZeroOne.
example (R : Type) [CommSemiring R] (n : ℕ) :
    genericMatrix R n = Matrix.of fun i j => X (finProdFinEquiv (i, j)) := rfl
example (q m : ℕ) (x : Fin m → Bool) :
    modGate q m x = decide ((Finset.univ.filter fun i => x i = true).card % q ≠ 0) := rfl
example (R : Type) [CommRing R] (ι : Type) (D : ℕ) :
    lowDegree R ι D = Submodule.span R (Cslib.BitString.monomial R '' {S | S.card ≤ D}) := rfl
example (R : Type) [CommRing R] (ι : Type) (S : Finset ι) (x : ι → Bool) :
    Cslib.BitString.monomial R S x = ∏ i ∈ S, Cslib.BitString.bitVal R (x i) := rfl
example (R : Type) [Zero R] [One R] (b : Bool) :
    bitVal R b = if b = true then 1 else 0 := rfl
example {n : ℕ} (x : BitString n) :
    weight x = (Finset.univ.filter fun i => x i = true).card := rfl

end AffineRung

/-! ## More reuse (`MoreReuse.lean`, frozen 2026-12-09) -/

section MoreReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.MoreReuse PNP.LimitedReuse

example (m : ℕ) : M m =
    (Cslib.GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m) := rfl
example : ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
    c.Computes interpretation (single (M m)) →
      3 * (reusedGates c).card ≤ m →
        (2 ^ m : ℕ) ^ 100 ≤ c.size ^ 99 :=
  pow_hundred_le_of_reusedGates_third
example : ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
    c.Computes interpretation (single (M m)) →
      99 * (reusedGates c).card ≤ 26 * m →
        (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 :=
  pow_thirteen_le_of_reusedGates
example (m : ℕ) : ∃ c : Circuit signature (2 ^ m) 1,
    c.Computes interpretation (single (M m)) ∧ 3 * (reusedGates c).card ≤ m :=
  exists_circuit_meets_third_cap m
example (t : ℕ) (ht : 1 ≤ t) : ∃ c : Circuit signature (2 ^ (99 * t)) 1,
    c.Computes interpretation (single (M (99 * t))) ∧ (reusedGates c).card = 26 * t :=
  exists_circuit_reusedGates_eq t ht

end MoreReuse

/-! ## Reuse mass (`ReuseMass.lean`, frozen 2026-12-09) -/

section ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open PNP.MoreReuse PNP.LimitedReuse PNP.ReuseMass

example {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    reusedFanOut c = ∑ g ∈ reusedGates c, readCount c (.gate g) := rfl

example : ∀ (u : ℕ), 2 ≤ u → ∀ c : Circuit signature (2 ^ (396 * u)) 1,
    c.Computes interpretation (single (M (396 * u))) →
      (reusedGates c).card + reusedFanOut c ≤ 2 ^ (300 * u - 7) →
        (2 ^ (396 * u) : ℕ) ^ 13 ≤ c.size ^ 12 := pow_thirteen_le_of_reuseMass
example : ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
    c.Computes interpretation (single (M m)) →
      (reusedGates c).card + reusedFanOut c ≤ 2 ^ (300 * (m / 396) - 7) →
        (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := frequently_pow_thirteen_le_of_reuseMass
example : ∀ (u : ℕ), 2 ≤ u → ∃ c : Circuit signature (2 ^ (396 * u)) 1,
    c.Computes interpretation (single (M (396 * u))) ∧
      (reusedGates c).card = (396 * u) ^ 2 ∧
        (reusedGates c).card + reusedFanOut c ≤ 2 ^ (300 * u - 7) :=
  exists_circuit_reusedGates_eq_sq

end ReuseMass

/-! ## Block tail (`BlockTail.lean`, frozen 2026-12-12) -/

section BlockTail

open PNP.BlockTail
open scoped BigOperators Finset

example {ι Ω : Type*} [Fintype Ω] (clash : ι → ι → Prop) (q : ℕ) (Y : ι → Ω → ℚ≥0) :
    Factors clash q Y = ∀ a : Fin q → ι, Pairwise (fun i j => ¬ clash (a i) (a j)) →
      (𝔼 x, ∏ i, Y (a i) x) = ∏ i, (𝔼 x, Y (a i) x) := rfl
example {ι Ω : Type*} [Fintype ι] (clash : ι → ι → Prop) [DecidableRel clash] (q : ℕ)
    (Y : ι → Ω → ℚ≥0) (t : ℚ≥0) :
    ClashBound clash q Y t =
      ∀ i x, 2 * (q : ℚ≥0) * (∑ j ∈ Finset.univ.filter (clash i), Y j x) ≤ t := rfl
example {ι Ω : Type*} [Fintype ι] [Fintype Ω] (Y : ι → Ω → ℚ≥0) (t : ℚ≥0) :
    tailProb Y t = 𝔼 x, if t ≤ ∑ i, Y i x then (1 : ℚ≥0) else 0 := rfl

example : ∀ {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Nonempty Ω] {clash : ι → ι → Prop}
    [DecidableRel clash] [Std.Refl clash] [Std.Symm clash] {q : ℕ} {Y : ι → Ω → ℚ≥0} {t : ℚ≥0},
    Factors clash q Y → ClashBound clash q Y t →
      tailProb Y t * (t / 2) ^ q ≤ (∑ i, 𝔼 x, Y i x) ^ q :=
  @disjointBlockTail
example : ∀ (n u v q : ℕ) [NeZero n]
    (A : Fin u → Finset (Fin v)) (Y : Fin u → Fin n → ℚ≥0) (t : ℚ≥0),
    let clash := fun i j => i = j ∨ ¬ Disjoint (A i) (A j)
    (∀ a : Fin q → Fin u, Pairwise (fun i j => ¬ clash (a i) (a j)) →
      (𝔼 x, ∏ i, Y (a i) x) = ∏ i, (𝔼 x, Y (a i) x)) →
    (∀ i x, 2 * (q : ℚ≥0) *
      (∑ j ∈ Finset.univ.filter (clash i), Y j x) ≤ t) →
    (𝔼 x, if t ≤ ∑ i, Y i x then (1 : ℚ≥0) else 0) * (t / 2) ^ q
      ≤ (∑ i, 𝔼 x, Y i x) ^ q :=
  disjointBlockTail_fin
example : ∀ {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Nonempty Ω] {clash : ι → ι → Prop}
    [DecidableRel clash] [Std.Refl clash] [Std.Symm clash] {q : ℕ} {Y : ι → Ω → ℚ≥0} {t : ℚ≥0},
    Factors clash q Y → ClashBound clash q Y t →
      tailProb Y t * t ^ q ≤ (2 * ∑ i, 𝔼 x, Y i x) ^ q :=
  @tailProb_mul_pow_le
example : ∀ {ι Ω : Type*} [Fintype ι] [Fintype Ω] [Nonempty Ω] {clash : ι → ι → Prop}
    [DecidableRel clash] [Std.Refl clash] [Std.Symm clash] {q : ℕ} {Y : ι → Ω → ℚ≥0} {t : ℚ≥0},
    Factors clash q Y → ClashBound clash q Y t → 0 < t → 8 * (∑ i, 𝔼 x, Y i x) ≤ t →
      tailProb Y t ≤ (1 / 4) ^ q :=
  @tailProb_le_quarter_pow
example :
    let A := fun i : Fin 4 => ({i} : Finset (Fin 4))
    let clash := fun i j => i = j ∨ ¬ Disjoint (A i) (A j)
    let Y := fun (i : Fin 4) (x : Fin 9) =>
      if x.val = 0 ∨ (x.val - 1) / 2 = i.val then (1 : ℚ≥0) else 0
    let p := tailProb Y 4
    let μ := ∑ i, 𝔼 x, Y i x
    ¬ clash 0 1 ∧ Factors clash 2 Y ∧ ClashBound clash 2 Y 4 ∧
      p = 1 / 9 ∧ μ = 4 / 3 ∧ p * (4 / 2) ^ 2 ≤ μ ^ 2 :=
  fourBlocks_nonvacuous

end BlockTail

/-! ## Cut width (`CutWidth.lean`, frozen 2026-12-12) -/

section CutWidth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open PNP.MoreReuse PNP.LimitedReuse PNP.ReuseMass PNP.CutWidth

example {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (w : Wire n c.size) :
    cutSources c w =
      let R := reusedGates c
      let step (prev : Wire n c.size → Finset (Fin c.size)) : Wire n c.size → Finset (Fin c.size)
        | .input _ => ∅
        | .gate g =>
          if g ∈ R then {g}
          else Finset.univ.biUnion fun a => prev ((c.program.lines g).wires a)
      step^[c.size] (fun _ => ∅) w := rfl
example {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (k : ℕ) :
    CutWidthLE c k = ((cutSources c (c.outputs 0)).card ≤ k ∧
      ∀ g ∈ reusedGates c,
        (Finset.univ.biUnion fun a => cutSources c ((c.program.lines g).wires a)).card ≤ k) := rfl

example : ∀ (t k : ℕ), 33 ≤ t → ∀ c : Circuit signature (2 ^ (99 * t)) 1,
    c.Computes interpretation (single (M (99 * t))) → CutWidthLE c k →
      2 ^ k * ((reusedGates c).card + 1) ≤ 2 ^ (3 * t - 5) →
        (2 ^ (99 * t) : ℕ) ^ 4 ≤ (2 ^ k * c.size) ^ 3 :=
  pow_four_le_of_cutWidth_budget
example : ∀ (t k : ℕ), 33 ≤ t → ∀ c : Circuit signature (2 ^ (99 * t)) 1,
    c.Computes interpretation (single (M (99 * t))) → CutWidthLE c k →
      (reusedGates c).card ≤ (99 * t) ^ 2 → 2 ^ k ≤ 99 * t →
        (2 ^ (99 * t) : ℕ) ^ 4 ≤ (2 ^ k * c.size) ^ 3 :=
  pow_four_le_of_cutWidth
example : ∀ (t k : ℕ), 33 ≤ t → ∀ c : Circuit signature (2 ^ (99 * t)) 1,
    c.Computes interpretation (single (M (99 * t))) → CutWidthLE c k →
      (reusedGates c).card ≤ (99 * t) ^ 2 → 2 ^ k ≤ 99 * t →
        (2 ^ (99 * t) : ℕ) ^ 13 ≤ c.size ^ 12 :=
  pow_thirteen_le_of_cutWidth
example : ∃ᶠ m in atTop, ∀ (k : ℕ) (c : Circuit signature (2 ^ m) 1),
    c.Computes interpretation (single (M m)) →
      CutWidthLE c k → (reusedGates c).card ≤ m ^ 2 → 2 ^ k ≤ m →
        (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 :=
  frequently_pow_thirteen_le_of_cutWidth
example : ∀ (t k : ℕ), 33 ≤ t → 2 ^ k ≤ 99 * t → ∃ c : Circuit signature (2 ^ (99 * t)) 1,
    c.Computes interpretation (single (M (99 * t))) ∧ CutWidthLE c k ∧
      (reusedGates c).card ≤ (99 * t) ^ 2 ∧
        2 ^ k * ((reusedGates c).card + 1) ≤ 2 ^ (3 * t - 5) :=
  exists_circuit_meets_cutWidth
example : ∀ (t : ℕ), 33 ≤ t → ∃ c : Circuit signature (2 ^ (99 * t)) 1,
    c.Computes interpretation (single (M (99 * t))) ∧
      (reusedGates c).card = (99 * t) ^ 2 ∧ CutWidthLE c 1 ∧
        2 ^ (99 * t) ≤ reusedFanOut c :=
  exists_circuit_cutWidth_one

end CutWidth

/-! ## Hybrid (`Hybrid.lean`, frozen 2026-12-12) -/

section Hybrid

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.MoreReuse PNP.LimitedReuse PNP.ReuseMass

example {n : ℕ} (c : Circuit signature n 1) (H : Finset (Fin c.size)) :
    lightMass c H = ∑ g ∈ (reusedGates c \ H), (1 + readCount c (.gate g)) := rfl

example {m : ℕ} (hm : 32 < m) (r : ℕ) (hr : r ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (M m)))
    (H : Finset (Fin c.size)) (hH : H ⊆ reusedGates c) :
    2 ^ (m + 16 * r) ≤ 4 * 2 ^ H.card * 19 ^ r * (2 * c.size + 1) +
      (32 * 2 ^ H.card * lightMass c H + 16 +
        computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) * 2 ^ (48 * r) :=
  hybrid_budget hm r hr c hc H hH
example (u : ℕ) (hu : 138 ≤ u)
    (c : Circuit signature (2 ^ (564 * u)) 1)
    (hc : c.Computes interpretation (single (M (564 * u))))
    (H : Finset (Fin c.size)) (hH : H ⊆ reusedGates c)
    (hh : H.card ≤ 94 * u) (hl : lightMass c H ≤ 2 ^ (86 * u - 7)) :
    (2 ^ (564 * u) : ℕ) ^ 13 ≤ c.size ^ 12 :=
  pow_thirteen_hybrid u hu c hc H hH hh hl
example :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        ∀ H ⊆ reusedGates c, 6 * H.card ≤ m →
          128 * lightMass c H ≤ 2 ^ (86 * (m / 564)) →
            (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 :=
  frequently_pow_thirteen_hybrid
example {n : ℕ} (c : Circuit signature n 1) :
    lightMass c ∅ = (reusedGates c).card + reusedFanOut c :=
  lightMass_empty c
example {n : ℕ} (c : Circuit signature n 1) (k : ℕ) :
    (reusedGates c).card + reusedFanOut c ≤ k ↔
      ∃ H ⊆ reusedGates c, H.card = 0 ∧ lightMass c H ≤ k :=
  reuseMass_le_iff_no_heavy c k
example {n : ℕ} (c : Circuit signature n 1) (k : ℕ) :
    (reusedGates c).card ≤ k ↔
      ∃ H ⊆ reusedGates c, H.card ≤ k ∧ lightMass c H = 0 :=
  reusedGates_le_iff_no_light c k
example (u : ℕ) (hu : 138 ≤ u) :
    ∃ c : Circuit signature (2 ^ (564 * u)) 1,
      c.Computes interpretation (single (M (564 * u))) ∧
        ∃ H ⊆ reusedGates c, H.card ≤ 94 * u ∧ lightMass c H ≤ 2 ^ (86 * u - 7) :=
  exists_circuit_meets_hybrid_caps u hu
example (u : ℕ) (hu : 138 ≤ u) :
    ∃ c : Circuit signature (2 ^ (564 * u)) 1,
      c.Computes interpretation (single (M (564 * u))) ∧
        (reusedGates c).card = (564 * u) ^ 2 ∧
        564 * u < 3 * (reusedGates c).card ∧
        2 ^ (300 * (564 * u / 396) - 7) < (reusedGates c).card + reusedFanOut c ∧
        ∃ z ∈ reusedGates c, readCount c (.gate z) = 2 ^ (564 * u) + 1 ∧
          lightMass c {z} + 3 = 3 * (564 * u) ^ 2 ∧
          lightMass c {z} ≤ 2 ^ (86 * u - 7) :=
  exists_circuit_beyond_both_caps u hu

end Hybrid

end PNP.Cook.Contract
