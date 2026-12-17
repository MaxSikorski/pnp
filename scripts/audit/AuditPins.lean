/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearSize
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.Quantitative
import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.TableauReduction
import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeEndpoint
import CslibFrontier.Computability.Complexity.FineGrained.Exponents
import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
import Mathlib.Algebra.Field.ZMod
import PNP.CookMain
import PNP.NPBridge

/-!
# Statement guard for the ETH / SETH refutation (cslib-frontier pin 6a7b771)

Each `example` compiles only while (a) an audited theorem keeps exactly its current type (up to
definitional equality) and (b) the definitions its meaning rests on keep their bodies (by `rfl`).
Not pinned: `Cslib.Complexity.SH_iff_WeakETH` (its module `WeakExponentialTimeHypothesis` is not
built in this checkout), Mathlib, and the machine's step function (`Turing.MultiTapeTM.step`).
-/

namespace PNP.EthContract

/-! ## The audited statements -/

example : ¬Cslib.Complexity.ETH := Cslib.Complexity.CountingNativeEndpoint.not_ETH
example : ¬Cslib.Complexity.SETH := Cslib.Complexity.CountingNativeEndpoint.not_SETH
example : ∀ k : ℕ, Cslib.Complexity.DecidableInSubexpTime (Cslib.Complexity.KSAT k)
    Cslib.Complexity.encCNF Cslib.Logic.PL.CNF.numVars :=
  Cslib.Complexity.CountingNativeEndpoint.decidableInSubexpTime_KSAT
example : ∀ k : ℕ, Cslib.Complexity.satExponent k = 0 :=
  Cslib.Complexity.CountingNativeEndpoint.satExponent_eq_zero
example : Cslib.Complexity.ETH ↔ 0 < Cslib.Complexity.satExponent 3 :=
  Cslib.Complexity.ETH_iff_satExponent_pos
example : Cslib.Complexity.SH →
    Cslib.Complexity.P Cslib.Complexity.encCNF ≠ Cslib.Complexity.NP Cslib.Complexity.encCNF :=
  Cslib.Complexity.SH.P_ne_NP
example : Cslib.Complexity.SH →
    Cslib.Complexity.ThreeSAT ∉ Cslib.Complexity.P Cslib.Complexity.encCNF :=
  Cslib.Complexity.SH.ThreeSAT_notMem_P
-- what makes `satExponent k = 0` meaningful: rate 1 is attained (exhaustive search), so the
-- infimum is over a nonempty set, and the zero is equivalent to subexponential decidability
example : ∀ k : ℕ, Cslib.Complexity.DecidableInExpTime (Cslib.Complexity.KSAT k)
    Cslib.Complexity.encCNF Cslib.Logic.PL.CNF.numVars 1 :=
  Cslib.Complexity.KSAT_decidableInExpTime_one
example : ∀ {k : ℕ}, Cslib.Complexity.satExponent k = 0 ↔
    Cslib.Complexity.DecidableInSubexpTime (Cslib.Complexity.KSAT k) Cslib.Complexity.encCNF
      Cslib.Logic.PL.CNF.numVars :=
  Cslib.Complexity.satExponent_eq_zero_iff_decidableInSubexpTime
example : Cslib.Complexity.ETH ↔ ∃ δ : ℝ, 0 < δ ∧ ¬Cslib.Complexity.DecidableInExpTime
    Cslib.Complexity.ThreeSAT Cslib.Complexity.encCNF Cslib.Logic.PL.CNF.numVars δ :=
  Cslib.Complexity.ETH_iff_exists_not_decidableInExpTime
-- the quantitative core: one counter per width, interpolation-scale time, polynomial space
example : ∀ k : ℕ, ∃ (count : ℕ × Cslib.Logic.PL.CNF ℕ → ℕ) (T S : ℕ × Cslib.Logic.PL.CNF ℕ → ℕ)
    (A c e a b : ℕ),
    Turing.MultiTapeTM.ComputableInO count
      (Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary Cslib.Complexity.encCNF)
      Cslib.Encoding.encNat T S ∧
    (∀ x, count x = if Cslib.Logic.PL.CNF.validDeclaredInput k x.1 x.2 then
      x.2.modelCountOn (Finset.range x.1) else 0) ∧
    (∀ x, (T x : ℝ) ≤ c * ((2 : ℝ) ^ ((A : ℝ) *
      Cslib.Complexity.SubexponentialSAT.interpolationScale x.1) *
      (((Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary Cslib.Complexity.encCNF x).length :
        ℝ) + 1) ^ e) + c) ∧
    (∀ x, S x ≤ a * ((Cslib.Encoding.encProd Turing.MultiTapeTM.encUnary
      Cslib.Complexity.encCNF x).length + 1) ^ b) :=
  Cslib.Complexity.CountingNativeEndpoint.exists_declaredCounter

/-! ## The hypotheses -/

example : Cslib.Complexity.ETH = ¬Cslib.Complexity.DecidableInSubexpTime Cslib.Complexity.ThreeSAT
    Cslib.Complexity.encCNF Cslib.Logic.PL.CNF.numVars := rfl
example : Cslib.Complexity.SETH = ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
    ¬Cslib.Complexity.DecidableInExpTime (Cslib.Complexity.KSAT k) Cslib.Complexity.encCNF
      Cslib.Logic.PL.CNF.numVars (1 - ε) := rfl
example : Cslib.Complexity.SH = ∀ p : ℝ, 0 < p → p < 1 →
    ¬Cslib.Complexity.DecidableInPowerExpTime Cslib.Complexity.SAT Cslib.Complexity.encCNF
      (fun φ => φ.numVars + φ.length + φ.vars.length) p := rfl
example : Cslib.Complexity.satExponent = fun k => Cslib.rateExponent
    (Cslib.Complexity.DecidableInExpTime (Cslib.Complexity.KSAT k) Cslib.Complexity.encCNF
      Cslib.Logic.PL.CNF.numVars) := rfl
example : Cslib.rateExponent = fun P => sInf {δ : ℝ | 0 ≤ δ ∧ P δ} := rfl

/-! ## Time classes in a parameter of the instance -/

example : @Cslib.Complexity.DecidableInSubexpTime.{0} = fun {α : Type} (A : Set α)
    (enc : α ↪ List Bool) (μ : α → ℕ) =>
    ∀ δ : ℝ, 0 < δ → Cslib.Complexity.DecidableInExpTime A enc μ δ := rfl
example : @Cslib.Complexity.DecidableInExpTime.{0} = fun {α : Type} (A : Set α)
    (enc : α ↪ List Bool) (μ : α → ℕ) (δ : ℝ) =>
    ∃ e : ℕ, Cslib.Complexity.DecidableInTimeO A enc
      fun a => (2 : ℝ) ^ (δ * (μ a : ℝ)) * (((enc a).length : ℝ) + 1) ^ e := rfl
example : @Cslib.Complexity.DecidableInTimeO.{0} = fun {α : Type} (A : Set α)
    (enc : α ↪ List Bool) (T : α → ℝ) =>
    ∃ c : ℕ, ∃ t s : α → ℕ, (∀ a, (t a : ℝ) ≤ c * T a + c) ∧
      Turing.MultiTapeTM.DecidableInTimeAndSpace A enc t s := rfl
example : @Cslib.Complexity.DecidableInPowerExpTime = fun {α : Type} (A : Set α)
    (enc : α ↪ List Bool) (μ : α → ℕ) (p : ℝ) =>
    ∃ C e : ℕ, Cslib.Complexity.DecidableInTimeO A enc
      fun a => (2 : ℝ) ^ ((C : ℝ) * ((μ a : ℝ) + 1) ^ p) * (((enc a).length : ℝ) + 1) ^ e := rfl
example : Cslib.Complexity.SubexponentialSAT.interpolationScale = fun n : ℕ =>
    (n : ℝ) * Real.log (Real.log ((n : ℝ) + 16)) ^ 2 / Real.sqrt (Real.log ((n : ℝ) + 16)) := rfl

/-! ## The machine model (cslib), two layers down -/

example : @Turing.MultiTapeTM.DecidableInTimeAndSpace.{0} = fun {α : Type} (L : Set α)
    (enc : α ↪ List Bool) (t s : α → ℕ) =>
    Turing.MultiTapeTM.ComputableInTimeAndSpace (Turing.MultiTapeTM.indicator L) enc
      ⟨fun b => [b], fun _ _ h => by simpa using h⟩ t s := rfl
example : @Turing.MultiTapeTM.ComputableInTimeAndSpace.{0, 0} = fun {α β : Type} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (t s : α → ℕ) =>
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      tm.ComputesFunInTimeAndSpace encIn encOut f t s := rfl
example : @Turing.MultiTapeTM.ComputesFunInTimeAndSpace.{0, 0, 0, 0} = fun {k : ℕ}
    {State Symbol α β : Type} (tm : Turing.MultiTapeTM k Symbol State) (encIn : α ↪ List Symbol)
    (encOut : β ↪ List Symbol) (f : α → β) (t s : α → ℕ) =>
    ∀ a, tm.ComputesInTimeAndSpace (encIn a) (encOut (f a)) (t a) (s a) := rfl
example : @Turing.MultiTapeTM.ComputesInTimeAndSpace.{0, 0} = fun {k : ℕ} {State Symbol : Type}
    (tm : Turing.MultiTapeTM k Symbol State) (input output : List Symbol) (t s : ℕ) =>
    tm.Computes input output ∧ tm.RunsInTime input t ∧ tm.RunsInSpace input s := rfl
example : @Turing.MultiTapeTM.Computes.{0, 0} = fun {k : ℕ} {State Symbol : Type}
    (tm : Turing.MultiTapeTM k Symbol State) (input output : List Symbol) =>
    ∃ u, (tm.runFrom (tm.initCfg input) u).Halted ∧
      (tm.runFrom (tm.initCfg input) u).output = output := rfl
example : @Turing.MultiTapeNTM.RunsInTime.{0, 0} = fun {k : ℕ} {State Symbol : Type}
    (ntm : Turing.MultiTapeNTM k Symbol State) (input : List Symbol) (t : ℕ) =>
    ∀ p : ntm.ComputationPath input, t ≤ p.time → p.last.Halted := rfl
example : @Turing.MultiTapeTM.indicator.{0} = fun {α : Type} (L : Set α) (x : α) =>
    @ite Bool (x ∈ L) (Classical.propDecidable _) true false := rfl
example : @Turing.Cfg.init.{0, 0} = fun {k : ℕ} {State Symbol : Type} (q₀ : State)
    (input : List Symbol) => (⟨some q₀, 1, fun _ _ => none, fun _ => 0, []⟩ :
      Turing.Cfg k Symbol State input) := rfl
example : @Turing.MultiTapeNTM.initCfg.{0, 0} = fun {k : ℕ} {State Symbol : Type}
    (ntm : Turing.MultiTapeNTM k Symbol State) (input : List Symbol) =>
    (Turing.Cfg.init ntm.q₀ input : Turing.Cfg k Symbol State input) := rfl
example : @Turing.MultiTapeNTM.Step.{0, 0} = fun {k : ℕ} {State Symbol : Type}
    {input : List Symbol} (ntm : Turing.MultiTapeNTM k Symbol State)
    (c₁ c₂ : Turing.Cfg k Symbol State input) =>
    match c₁.state with
    | none => c₂ = c₁
    | some q => ∃ action, ntm.Tr q c₁.inputSymbol c₁.workTapeSymbols action ∧
        c₂ = action.apply c₁ := rfl
example {k : ℕ} {State Symbol : Type} {input : List Symbol}
    (action : Turing.Action k Symbol State) (cfg : Turing.Cfg k Symbol State input) :
    action.apply cfg = ⟨action.state, Turing.moveInputPos cfg.inputPos action.inputTape,
      fun i => match (action.workTapes i).1 with
        | none => cfg.workTapes i
        | some s => Function.update (cfg.workTapes i) (cfg.workTapePos i) s,
      fun i => cfg.workTapePos i + (action.workTapes i).2,
      cfg.output ++ action.output.toList⟩ := rfl
example : @Turing.MultiTapeTM.ComputableInO.{0, 0} = fun {α β : Type} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (T S : α → ℕ) =>
    ∃ c, Turing.MultiTapeTM.ComputableInTimeAndSpace f encIn encOut (fun a => c * (T a + 1))
      (fun a => c * (S a + 1)) ∧ ∀ a, (encOut (f a)).length ≤ c * (S a + 1) := rfl

/-! ## Problems, encoding and variable count -/

example : Cslib.Complexity.KSAT = fun k : ℕ =>
    {φ : Cslib.Logic.PL.CNF ℕ | (∀ c ∈ φ, c.length ≤ k) ∧ φ.Satisfiable} := rfl
example : Cslib.Complexity.ThreeSAT =
    {φ : Cslib.Logic.PL.CNF ℕ | (∀ c ∈ φ, c.length ≤ 3) ∧ φ.Satisfiable} := rfl
example : Cslib.Complexity.SAT = {φ : Cslib.Logic.PL.CNF ℕ | φ.Satisfiable} := rfl
example : Cslib.Complexity.encCNF = Cslib.Encoding.encList (Cslib.Encoding.encList
    (Cslib.Encoding.encProd Cslib.Encoding.encNat Cslib.Encoding.encBool)) := rfl
example (l : List Bool) :
    Cslib.Encoding.delimit l = l.flatMap (fun b => [true, b]) ++ [false] := rfl
example (n : ℕ) : Cslib.Encoding.encNat n = n.bits := rfl
example (b : Bool) : Cslib.Encoding.encBool b = [b] := rfl
example {α β : Type} (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) (p : α × β) :
    Cslib.Encoding.encProd e₁ e₂ p = Cslib.Encoding.delimit (e₁ p.1) ++ e₂ p.2 := rfl
example {α : Type} (e : α ↪ List Bool) (l : List α) :
    Cslib.Encoding.encList e l = l.flatMap (Cslib.Encoding.delimit ∘ e) := rfl
example (n : ℕ) : Turing.MultiTapeTM.encUnary n = List.replicate n true := rfl
example (φ : Cslib.Logic.PL.CNF ℕ) : φ.numVars = φ.vars.toFinset.card := rfl
example (φ : Cslib.Logic.PL.CNF ℕ) : φ.vars = φ.flatten.map Prod.fst := rfl
example (φ : Cslib.Logic.PL.CNF ℕ) : φ.Satisfiable = ∃ σ : ℕ → Bool, φ.eval σ = true := rfl
example (σ : ℕ → Bool) (φ : Cslib.Logic.PL.CNF ℕ) :
    φ.eval σ = φ.all (Cslib.Logic.PL.Clause.eval σ) := rfl
example (σ : ℕ → Bool) (c : Cslib.Logic.PL.Clause ℕ) :
    c.eval σ = c.any (Cslib.Logic.PL.Literal.eval σ) := rfl
example (σ : ℕ → Bool) (l : Cslib.Logic.PL.Literal ℕ) :
    Cslib.Logic.PL.Literal.eval σ l = (σ l.1 == l.2) := rfl
example (k N : ℕ) (φ : Cslib.Logic.PL.CNF ℕ) : Cslib.Logic.PL.CNF.validDeclaredInput k N φ =
    ((φ.all fun c => decide (c.length ≤ k)) && (φ.vars.all fun v => decide (v < N))) := rfl
example (φ : Cslib.Logic.PL.CNF ℕ) (d : Finset ℕ) : φ.modelCountOn d =
    (Finset.univ.filter fun σ : d → Bool =>
      φ.eval (fun v => if h : v ∈ d then σ ⟨v, h⟩ else false) = true).card := rfl

/-! ## P and NP on CNF instances (for `SH.P_ne_NP`) -/

example : @Cslib.Complexity.P.{0} = fun {α : Type} (enc : α ↪ List Bool) =>
    {A : Set α | ∃ f : α → Bool, Turing.MultiTapeTM.ComputableInPolyTime f enc
      Cslib.Encoding.encBool ∧ ∀ a, a ∈ A ↔ f a = true} := rfl
example : @Cslib.Complexity.NP = fun {α : Type} (enc : α ↪ List Bool) =>
    {A : Set α | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V (Cslib.Encoding.encProd enc
        Turing.MultiTapeTM.encBits) Cslib.Encoding.encBool ∧
      Cslib.Complexity.IsVerifier enc p V A} := rfl
example : @Cslib.Complexity.IsVerifier = fun {α : Type} (enc : α ↪ List Bool)
    (p : Polynomial ℕ) (V : α × List Bool → Bool) (A : Set α) =>
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true := rfl
example : ∀ {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool},
    Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut ↔
      ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
        Turing.MultiTapeTM.ComputableInTimeAndSpace f encIn encOut
          (fun a => t (encIn a).length) (fun a => s (encIn a).length) :=
  fun {_ _ _ _ _} => Turing.MultiTapeTM.computableInPolyTime_def
example : Cslib.PolynomiallyBounded = fun f : ℕ → ℕ => ∃ d : ℕ, f ≤ᶠ[Filter.atTop] (· ^ d) := rfl

section MachineModel

open Turing
example {k : ℕ} {State Symbol : Type} {input : List Symbol} (cfg : Cfg k Symbol State input) :
    cfg.inputSymbol = if h₁ : cfg.inputPos = 0 then none
      else if h₂ : cfg.inputPos = input.length + 1 then none
      else input[cfg.inputPos.val - 1]'(by grind) := rfl
example {k : ℕ} {State Symbol : Type} {input : List Symbol} (cfg : Cfg k Symbol State input)
    (i : Fin k) : cfg.workTapeSymbols i = cfg.workTapes i (cfg.workTapePos i) := rfl
example {k : ℕ} {State Symbol : Type} {input : List Symbol} (cfg : Cfg k Symbol State input) :
    cfg.Halted = (cfg.state = none) := rfl
example {k : ℕ} {Symbol State : Type} (a : Action k Symbol State) :
    a = ⟨a.inputTape, a.workTapes, a.output, a.state⟩ := rfl
example {k : ℕ} {Symbol State : Type} (a : Action k Symbol State) (i : Fin k) :
    (a.workTapes i : Option (Option Symbol) × SignType) = a.workTapes i := rfl
example {k : ℕ} {State Symbol : Type} {ntm : MultiTapeNTM k Symbol State} {input : List Symbol}
    (p : ntm.RunPath input) : p.time = p.length := rfl
example {k : ℕ} {State Symbol : Type} {ntm : MultiTapeNTM k Symbol State} {input : List Symbol}
    (p : ntm.ComputationPath input) : p.time = p.toRunPath.length := rfl
example {k : ℕ} {State Symbol : Type} {ntm : MultiTapeNTM k Symbol State} {input : List Symbol}
    (p : ntm.ComputationPath input) : p.toRunPath.head = ntm.initCfg input := p.head_eq
example {k : ℕ} {State Symbol : Type} (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) :
    ntm.RunPath input = RelSeries (ntm.stepRel input) := rfl
example {k : ℕ} {State Symbol : Type} (ntm : MultiTapeNTM k Symbol State) (input : List Symbol) :
    ntm.stepRel input = {(c, c') | ntm.Step c c'} := rfl
example {k : ℕ} {State Symbol : Type} (tm : MultiTapeTM k Symbol State) :
    ∀ (q : State) (i : Option Symbol) (w : Fin k → Option Symbol),
      ∃! action, tm.Tr q i w action := tm.deterministic
example {k : ℕ} {State Symbol : Type} (tm : MultiTapeTM k Symbol State) {input : List Symbol}
    (cfg : Cfg k Symbol State input) (t : ℕ) : tm.runFrom cfg t = tm.step^[t] cfg := rfl
example {k : ℕ} {State Symbol : Type} (tm : MultiTapeTM k Symbol State) {input : List Symbol}
    (c c' : Cfg k Symbol State input) : tm.Step c c' ↔ tm.step c = c' := MultiTapeTM.step_iff
example : @MultiTapeTM.ComputableInTimeAndSpace.{0, 0} = fun {α β : Type} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) (t s : α → ℕ) =>
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      tm.ComputesFunInTimeAndSpace encIn encOut f t s := rfl
example {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (input : List Bool) :
    ¬ tm.RunsInTime input 0 := by
  intro h
  have hp := h ⟨RelSeries.singleton _ (tm.initCfg input), rfl⟩ (Nat.zero_le _)
  simp [RelSeries.last_singleton, Cfg.Halted, MultiTapeNTM.initCfg] at hp
open Cslib.Complexity Filter in
example : ∃ A : Set (List Bool),
    ¬ DecidableInTimeO A MultiTapeTM.encBits fun a => ((a.length : ℕ) : ℝ) := by
  refine ⟨{x | timeDiagonal (fun n => n * n) x = true}, fun h => ?_⟩
  have hJ : ∀ c : ℕ, ∀ᶠ n in atTop, c * n + c ≤ n * n := fun c => by
    filter_upwards [eventually_ge_atTop (c + 1)] with n hn
    nlinarith
  apply setOf_timeDiagonal_notMem_DTIME (f := fun n => n) hJ
  exact mem_DTIME_iff_decidableInTimeO.mpr h
example (δ : ℝ) (n : ℕ) : (2 : ℝ) ^ (δ * (n : ℝ)) = Real.rpow 2 (δ * (n : ℝ)) := rfl

end MachineModel

end PNP.EthContract

/-!
# Statement guard for "VP ⊂ VNP over every field" (cslib-frontier pin 6a7b771)

`Cslib.Circuits.Arithmetic.VP_ssubset_VNP` (Corollary M.4 of Anthropic's "VP ≠ VNP over every
field", 23 November 2026) and `Cslib.Circuits.Arithmetic.size_gt_of_charP` (Theorem M.3) are worth
only as much as the definitions they rest on. This file has three parts.

1. `PNP.VPVNP.Contract`: every `example` compiles only while (a) each audited theorem has exactly
   the type written here (up to definitional equality), and (b) the definitions its meaning rests
   on keep the bodies written here, by `rfl`.
2. `PNP.VPVNP.Witness`: non-vacuity witnesses (VP contains the determinant, and the permanent in
   characteristic 2; HC has circuits; VNP excludes high degree; HC_2 and HC_3 by hand).
3. `PNP.VPVNP.Lab` and `PNP.VPVNP.Bridge`: the lab's own `Statement.lean` definitions, transcribed
   from the paper's printed copy, and proofs that its `MainTheorem` and `Separation` follow from
   the pinned theorems, and that cslib's `VP` and `VNP` agree with the lab's.

Nothing here says anything about P vs NP: VP and VNP are algebraic (Valiant) classes.
-/

namespace PNP.VPVNP

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

section Contract

universe u v

/-! ## The audited statements -/

-- Corollary M.4
example : ∀ (F : Type u) [Field F], VP F ⊂ VNP F := @VP_ssubset_VNP.{u}

-- Theorem M.3, with the constant `c = 1 / 1600²` written out
example : ∀ (p : ℕ), p = 0 ∨ p.Prime → ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
      (ComputedWithin ((hcFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) ∧
      (p ≠ 2 → ComputedWithin ((permFamily F).poly m) s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) :=
  @size_gt_of_charP.{u}

-- The three statements the corollary is assembled from
example : ∀ {F : Type u} [Field F] {G : PolynomialFamily F} {m₀ : ℕ},
    (∀ m ≥ m₀, ∀ s : ℕ, ComputedWithin (G.poly m) s →
      (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s) → G ∉ VP F :=
  @PolynomialFamily.not_mem_VP_of_rpow_lt.{u}
example : ∀ {K : Type u} [CommRing K], hcFamily K ∈ VNP K := @hcFamily_mem_VNP.{u}
example : ∀ {K : Type u} [CommSemiring K], VP K ⊆ VNP K := @VP_subset_VNP.{u}

-- Supporting facts used by the audit: VP by node counts, and HC is a p-family
example : ∀ {K : Type u} [CommSemiring K] {f : PolynomialFamily K},
    f ∈ VP K ↔ f.IsPFamily ∧ ∃ b : ℕ → ℕ, PolynomiallyBounded b ∧
      ∀ n, ComputedWithin (f.poly n) (b n) := @mem_VP_iff.{u}
example : ∀ {K : Type u} [CommSemiring K], (hcFamily K).IsPFamily := @isPFamily_hcFamily.{u}

-- `⊂` is strict inclusion, definitionally
example (F : Type u) [Field F] : (VP F ⊂ VNP F) ↔ (VP F ⊆ VNP F ∧ ¬ VNP F ⊆ VP F) := Iff.rfl

/-! ## The classes, body by body -/

example : @PolynomialFamily.mk.{u} = fun {K : Type u} [CommSemiring K] (vars : ℕ → ℕ)
    (poly : ∀ n, MvPolynomial (Fin (vars n)) K) => (⟨vars, poly⟩ : PolynomialFamily K) := rfl
example : ∀ {K : Type u} [CommSemiring K] (f : PolynomialFamily K),
    f = ⟨f.vars, f.poly⟩ := fun _ => rfl
example : @PolynomialFamily.IsPFamily.{u} = fun {K : Type u} [CommSemiring K]
    (f : PolynomialFamily K) =>
    PolynomiallyBounded f.vars ∧ PolynomiallyBounded fun n => (f.poly n).totalDegree := rfl
example : PolynomiallyBounded = fun f : ℕ → ℕ => ∃ d : ℕ, f ≤ᶠ[Filter.atTop] (· ^ d) := rfl
example : @VP.{u} = fun (K : Type u) [CommSemiring K] =>
    {f : PolynomialFamily K | f.IsPFamily ∧ ∃ c : ∀ n, Circuit (arithSignature K) (f.vars n) 1,
      PolynomiallyBounded (fun n => (c n).size) ∧ ∀ n, (c n).polynomial 0 = f.poly n} := rfl
example : @VNP.{u} = fun (K : Type u) [CommSemiring K] =>
    {f : PolynomialFamily K | ∃ (m : ℕ → ℕ) (g : ∀ n, MvPolynomial (Fin (f.vars n + m n)) K),
      (⟨fun n => f.vars n + m n, g⟩ : PolynomialFamily K) ∈ VP K ∧
        ∀ n, f.poly n = booleanSum (m n) (g n)} := rfl
example : ∀ {K : Type u} [CommSemiring K] {n : ℕ} (m : ℕ) (P : MvPolynomial (Fin (n + m)) K),
    booleanSum m P = ∑ e : Fin m → Bool, projection (booleanAssignment e) P := fun _ _ => rfl
example : ∀ {K : Type u} [CommSemiring K] {n m : ℕ} (e : Fin m → Bool),
    (booleanAssignment e : Fin (n + m) → Fin n ⊕ K) =
      Fin.append Sum.inl fun i => Sum.inr (bif e i then 1 else 0) := fun _ => rfl
example : ∀ {K : Type u} [CommSemiring K] {σ τ : Type v} (ρ : τ → σ ⊕ K),
    (projection ρ : MvPolynomial τ K →ₐ[K] MvPolynomial σ K) =
      aeval fun i => Sum.elim X (fun a => C a) (ρ i) := fun _ => rfl

/-! ## The size measure and the circuit model -/

example : ∀ {K : Type u} [CommSemiring K] {σ : Type v} (P : MvPolynomial σ K) (s : ℕ),
    ComputedWithin P s = ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature K) n 1),
      n + c.size ≤ s ∧ rename x (c.polynomial 0) = P := fun _ _ => rfl
example : ∀ {K : Type u} [CommSemiring K] {n m : ℕ} (c : Circuit (arithSignature K) n m)
    (j : Fin m), c.polynomial j = c.eval (arithInterpretationWith K C) X j := fun _ _ => rfl
-- the gates: addition and multiplication of arity two, a constant of arity zero for each `a : K`
noncomputable example : (∀ {F : Type u} {motive : ArithOp F → Sort v}, motive .add → motive .mul →
    (∀ c, motive (.const c)) → ∀ t, motive t) := @ArithOp.rec.{v, u}
example (F : Type u) : arithSignature F = ⟨ArithOp F, ArithOp.arity F⟩ := rfl
example (F : Type u) : ArithOp.arity F .add = 2 := rfl
example (F : Type u) : ArithOp.arity F .mul = 2 := rfl
example (F : Type u) (c : F) : ArithOp.arity F (.const c) = 0 := rfl
example (F : Type u) {R : Type v} [Add R] [Mul R] (k : F → R) (x : Fin 2 → R) :
    arithInterpretationWith F k .add x = x 0 + x 1 := rfl
example (F : Type u) {R : Type v} [Add R] [Mul R] (k : F → R) (x : Fin 2 → R) :
    arithInterpretationWith F k .mul x = x 0 * x 1 := rfl
example (F : Type u) {R : Type v} [Add R] [Mul R] (k : F → R) (c : F) (x : Fin 0 → R) :
    arithInterpretationWith F k (.const c) x = k c := rfl
-- a circuit: a straight-line program (its gate count is `size`) plus output wires
example : ∀ {σ : Signature.{u}} {n m size : ℕ}, Program σ n size →
    (Fin m → Wire n size) → Circuit σ n m := @Circuit.mk
example : ∀ {σ : Signature.{u}} {n m : ℕ} {U : Type v} (c : Circuit σ n m)
    (I : Interpretation σ U) (x : Fin n → U), c.eval I x = c.program.trace I x ∘ c.outputs :=
  fun _ _ _ => rfl
-- programs are lists of lines, each line reading inputs or earlier gates only
example : ∀ {σ : Signature.{u}} {n : ℕ}, Program σ n 0 := @Program.empty
example : ∀ {σ : Signature.{u}} {n g : ℕ}, Program σ n g → Line σ n g → Program σ n (g + 1) :=
  @Program.gate
example : ∀ {σ : Signature.{u}} {n g : ℕ} (op : σ.Op), (Fin (σ.Arity op) → Wire n g) →
    Line σ n g := @Line.mk
example : ∀ {n g : ℕ}, Fin n → Wire n g := @Wire.input
example : ∀ {n g : ℕ}, Fin g → Wire n g := @Wire.gate
example : ∀ {σ : Signature.{u}} {n g : ℕ} {U : Type v} (p : Program σ n g)
    (I : Interpretation σ U) (x : Fin n → U), p.trace I x = Wire.elim x (p.eval I x) :=
  fun _ _ _ => rfl
example : ∀ {σ : Signature.{u}} {n g : ℕ} {U : Type v} (line : Line σ n g)
    (I : Interpretation σ U) (x : Fin n → U) (gates : Fin g → U),
    line.eval I x gates = I line.op (Wire.elim x gates ∘ line.wires) := fun _ _ _ _ => rfl
example : ∀ {σ : Signature.{u}} {n g : ℕ} {U : Type v} (p : Program σ n g) (line : Line σ n g)
    (I : Interpretation σ U) (x : Fin n → U),
    (p.gate line).eval I x = Fin.lastCases (line.eval I x (p.eval I x)) (p.eval I x) :=
  fun _ _ _ _ => rfl

/-! ## The two polynomial families -/

example : @hcFamily.{u} = fun (K : Type u) [CommSemiring K] =>
    (⟨fun n => n * n, fun n => (genericMatrix K n).hamiltonianCycleSum⟩ : PolynomialFamily K) :=
  rfl
example : @permFamily.{u} = fun (K : Type u) [CommSemiring K] =>
    (⟨fun n => n * n, fun n => (genericMatrix K n).permanent⟩ : PolynomialFamily K) := rfl
example : ∀ (K : Type u) [CommSemiring K] (n : ℕ), genericMatrix K n =
    Matrix.of fun i j => (X (finProdFinEquiv (i, j)) : MvPolynomial (Fin (n * n)) K) :=
  fun _ _ _ => rfl
open Classical in
example : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
    (M : Matrix ι ι R),
    M.hamiltonianCycleSum = ∑ σ : Equiv.Perm ι with σ.IsCycleOn Set.univ, ∏ i, M i (σ i) :=
  fun _ => rfl
example : ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
    (M : Matrix ι ι R), M.permanent = ∑ σ : Equiv.Perm ι, ∏ i, M (σ i) i := fun _ => rfl
example : ∀ {α : Type u} (f : Equiv.Perm α) (s : Set α),
    f.IsCycleOn s = (Set.BijOn f s s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → f.SameCycle x y) :=
  fun _ _ => rfl

end Contract

/-! ## Non-vacuity witnesses -/

section Witness

universe u

-- `VP` contains the determinant, so it is not empty or trivially small
example (F : Type u) [Field F] : detFamily F ∈ VP F := detFamily_mem_VP

-- `HC` is a p-family in `VNP` and outside `VP`: excluded by circuit size alone
example (F : Type u) [Field F] : (hcFamily F).IsPFamily ∧ hcFamily F ∈ VNP F ∧
    hcFamily F ∉ VP F := by
  refine ⟨isPFamily_hcFamily, hcFamily_mem_VNP, ?_⟩
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨m₀, hm⟩ := size_gt_of_charP.{u} p (CharP.char_is_prime_or_zero F p).symm
  exact PolynomialFamily.not_mem_VP_of_rpow_lt (fun m hm' s => (hm F m hm' s).1)

-- the lower bound is not vacuous: every `HC_m` has some (exponential-size) circuit
example (F : Type u) [Field F] (m : ℕ) : ∃ s, ComputedWithin ((hcFamily F).poly m) s := by
  classical
  have h := ComputedWithin.sum (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
      σ.IsCycleOn Set.univ) (f := fun σ => ∏ i, genericMatrix F m i (σ i))
    fun σ _ => ComputedWithin.prod Finset.univ fun i _ =>
      (computedWithin_X (K := F) (finProdFinEquiv (i, σ i)) : ComputedWithin _ 1)
  show ∃ s, ComputedWithin (Matrix.hamiltonianCycleSum (genericMatrix F m)) s
  exact ⟨_, by unfold Matrix.hamiltonianCycleSum; convert h⟩

-- `VNP` is not everything: `X ^ 2 ^ n` (degree too large) is outside it
example (F : Type u) [Field F] : powTwoPowFamily F ∉ VNP F := by
  intro h
  obtain ⟨-, hdeg⟩ := VNP.isPFamily h
  obtain ⟨n, hn⟩ := hdeg.eventually_lt_two_pow.exists
  simp [powTwoPowFamily, totalDegree_X_pow] at hn

-- in characteristic 2 the permanent is the determinant, hence in `VP`: the guard `p ≠ 2` in
-- `size_gt_of_charP` is necessary, and `VP` really contains permanent-shaped families
theorem det_eq_perm_char2 (n : ℕ) :
    (genericMatrix (ZMod 2) n).det = (genericMatrix (ZMod 2) n).permanent := by
  rw [Matrix.det_apply, Matrix.permanent]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
  · rw [h, Units.neg_smul, one_smul, CharTwo.neg_eq]

example : permFamily (ZMod 2) ∈ VP (ZMod 2) := by
  have : permFamily (ZMod 2) = detFamily (ZMod 2) := by
    unfold permFamily detFamily
    congr
    funext n
    exact (det_eq_perm_char2 n).symm
  exact this ▸ detFamily_mem_VP

-- small cases of `HC`: one directed 2-cycle, two directed 3-cycles
noncomputable abbrev x {n : ℕ} (i j : Fin n) : MvPolynomial (Fin (n * n)) ℚ :=
  X (finProdFinEquiv (i, j))

example : (genericMatrix ℚ 2).hamiltonianCycleSum = x 0 1 * x 1 0 := by
  rw [Matrix.hamiltonianCycleSum_eq_sum_orders (k := 1)]
  have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin 2) => π 0 = 0) = {1} := by decide
  rw [hset, Finset.sum_singleton]
  simp [Fin.prod_univ_two, genericMatrix]

example : (genericMatrix ℚ 3).hamiltonianCycleSum =
    x 0 1 * x 1 2 * x 2 0 + x 0 2 * x 2 1 * x 1 0 := by
  rw [Matrix.hamiltonianCycleSum_eq_sum_orders (k := 2)]
  have hset : (Finset.univ.filter fun π : Equiv.Perm (Fin 3) => π 0 = 0) =
      {1, Equiv.swap 1 2} := by decide
  have r0 : finRotate (2 + 1) 0 = 1 := by decide
  have r1 : finRotate (2 + 1) 1 = 2 := by decide
  have r2 : finRotate (2 + 1) 2 = 0 := by decide
  have s0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  have s1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
  have s2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
  rw [hset, Finset.sum_pair (by decide)]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    genericMatrix, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, r0, r1, r2, s0, s1, s2, mul_one]
  ring

end Witness

/-! ## The lab's own statement follows from the pinned theorems

`PNP.VPVNP.Lab` transcribes `Computes`, `hc`, `perm`, `Beyond`, `MainTheorem`, `Family`, `VP`,
`VNP` and `Separation` from anthropics/formal-math `vp-vnp/Statement.lean` as printed in the
paper (Section 3). `PNP.VPVNP.Bridge` proves the lab's `MainTheorem` and `Separation` from
cslib's `size_gt_of_charP`, `hcFamily_mem_VNP` and `mem_VP_iff`, and that cslib's `VP`/`VNP`
agree exactly with the lab's on families whose variables are `Fin (vars n)`. -/

namespace Lab

universe u

def Computes {R : Type u} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type u) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
    ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def Separation : Prop := ∀ (F : Type u) [Field F], VP F ⊂ VNP F

noncomputable def perm (F : Type u) [CommSemiring F] (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i, X (σ i, i)

open Classical in
noncomputable def hc (F : Type u) [CommSemiring F] (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  ∑ σ : Equiv.Perm (Fin m) with σ.IsCycleOn Set.univ, ∏ i, X (i, σ i)

def Beyond (c : ℝ) (m s : ℕ) : Prop := (m : ℝ) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ)) < s

def MainTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s : ℕ,
    (Computes (hc F m) s → Beyond c m s) ∧ (p ≠ 2 → Computes (perm F m) s → Beyond c m s)

end Lab

namespace Bridge

universe u

-- The converse of `ComputedWithin.exists_steps`, with the same `s`: a lab gate list of length
-- `s` gives a cslib circuit with one input per variable entry and one gate per other entry.
theorem computedWithin_of_labComputes {R : Type u} {V : Type} [CommSemiring R]
    {f : MvPolynomial V R} {s : ℕ} (h : Lab.Computes f s) : ComputedWithin f s := by
  classical
  obtain ⟨l, hl, k0, hk0, rfl⟩ := h
  set Vpos : Finset ℕ := (Finset.range s).filter fun k => ∃ v : V, l k = X v with hVpos
  set n := Vpos.card
  let e : Fin n ≃ {k // k ∈ Vpos} := Vpos.equivFin.symm
  have hmem : ∀ i : Fin n, ∃ v : V, l (e i) = X v := fun i => (Finset.mem_filter.1 (e i).2).2
  let x : Fin n → V := fun i => (hmem i).choose
  have hx : ∀ i, l (e i) = X (x i) := fun i => (hmem i).choose_spec
  let sub : (Fin n → MvPolynomial V R) → V → MvPolynomial V R := fun z v =>
    if h : ∃ i, x i = v then z h.choose else 0
  let G : ℕ → (Fin n → MvPolynomial V R) → MvPolynomial V R := fun k z => aeval (sub z) (l k)
  have hvar : ∀ k < s, (∃ v, l k = X v) → ∃ j : Fin n, l k = X (x j) ∧ G k = fun z => z j := by
    intro k hk hv
    have hkV : k ∈ Vpos := Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, hv⟩
    let i := e.symm ⟨k, hkV⟩
    have hi : (e i : ℕ) = k := by simp [i]
    have hlk : l k = X (x i) := hi ▸ hx i
    have hex : ∃ i', x i' = x i := ⟨i, rfl⟩
    refine ⟨hex.choose, by rw [hlk, hex.choose_spec], funext fun z => ?_⟩
    show aeval (sub z) (l k) = z hex.choose
    rw [hlk, aeval_X]
    exact dite_eq_left hex
  have hG : ∀ k < s, G k (X ∘ x) = l k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases hl k hk with hv | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
      · obtain ⟨jj, hjj, hGk⟩ := hvar k hk hv
        rw [hGk, hjj]
        rfl
      · simp only [G, ha, aeval_C, algebraMap_eq]
      · have h1 := ih i hi (by omega)
        have h2 := ih j hj (by omega)
        simp only [G] at h1 h2 ⊢
        rw [he, map_add, h1, h2]
      · have h1 := ih i hi (by omega)
        have h2 := ih j hj (by omega)
        simp only [G] at h1 h2 ⊢
        rw [he, map_mul, h1, h2]
  let I := arithInterpretationWith R (C : R → MvPolynomial V R)
  let T : ℕ → Set ((Fin n → MvPolynomial V R) → MvPolynomial V R) := fun t =>
    {g | ∃ k < t, g = G k}
  have hsyn : ∀ t ≤ s, Synthesis I (inputs n) (T t)
      ((Finset.range t).filter fun k => ¬ ∃ v : V, l k = X v).card := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa [T] using (Synthesis.of_subset (I := I) (s := inputs n)
        (Set.empty_subset (inputs n)))
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      have hstep : Synthesis I (inputs n ∪ T t) {G t}
          (if ∃ v : V, l t = X v then 0 else 1) := by
        by_cases hv : ∃ v : V, l t = X v
        · rw [ite_eq_left hv]
          obtain ⟨jj, -, hGt⟩ := hvar t (by omega) hv
          exact Synthesis.of_mem (Or.inl ⟨jj, hGt.symm⟩)
        · rw [ite_eq_right hv]
          rcases hl t (by omega) with h | ⟨a, ha⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
          · exact absurd h hv
          · have : G t = fun _ => C a := funext fun z => by
              simp only [G, ha, aeval_C, algebraMap_eq]
            rw [this]
            exact Synthesis.arith_const a
          · have : G t = fun z => G i z + G j z := funext fun z => by
              simp only [G, he, map_add]
            rw [this]
            exact Synthesis.arith_add (Or.inr ⟨i, hi, rfl⟩) (Or.inr ⟨j, hj, rfl⟩)
          · have : G t = fun z => G i z * G j z := funext fun z => by
              simp only [G, he, map_mul]
            rw [this]
            exact Synthesis.arith_mul (Or.inr ⟨i, hi, rfl⟩) (Or.inr ⟨j, hj, rfl⟩)
      refine (ih.comp hstep).mono le_rfl ?_ ?_
      · rintro g ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact Or.inl ⟨k, hk, rfl⟩
        · exact Or.inr rfl
      · rw [Finset.range_add_one, Finset.filter_insert]
        by_cases hv : ∃ v : V, l t = X v
        · simp [hv]
        · rw [ite_eq_left hv, ite_eq_right hv, Finset.card_insert_of_notMem (by simp)]
  obtain ⟨c, hc, hsize⟩ := ((hsyn s le_rfl).mono le_rfl
    (Set.singleton_subset_iff.2 ⟨k0, hk0, rfl⟩) le_rfl).exists_circuit
  refine ⟨n, x, c, ?_, ?_⟩
  · have := Finset.card_filter_add_card_filter_not (s := Finset.range s)
      (p := fun k => ∃ v : V, l k = X v)
    simp only [Finset.card_range, ← hVpos] at this
    omega
  · rw [Circuit.rename_polynomial, hc]
    exact hG k0 hk0

theorem labComputes_iff {R : Type u} {V : Type} [CommSemiring R] {f : MvPolynomial V R}
    {s : ℕ} : Lab.Computes f s ↔ ComputedWithin f s :=
  ⟨computedWithin_of_labComputes, fun h => h.exists_steps⟩

/-! ### Bounds of the form `n ^ a + a` -/

theorem le_pow_add_of_pb {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ a, ∀ n, f n ≤ n ^ a + a := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.1 hf
  refine ⟨d + c * 2 ^ d, fun n => (h n).trans ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : c ≤ c * 2 ^ d := Nat.le_mul_of_pos_right c (Nat.two_pow_pos d)
    simp only [zero_add, one_pow, mul_one]
    exact le_trans this (le_trans (Nat.le_add_left _ d) (Nat.le_add_left _ _))
  · have h1 : (n + 1) ^ d ≤ 2 ^ d * n ^ d := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
    have h2 : c * 2 ^ d < 2 ^ (c * 2 ^ d) := Nat.lt_two_pow_self
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      simp only [one_pow, mul_one, Nat.reduceAdd] at h1 ⊢
      nlinarith
    · have h3 : 2 ^ (c * 2 ^ d) ≤ n ^ (c * 2 ^ d) := Nat.pow_le_pow_left h _
      have h4 : n ^ (d + c * 2 ^ d) = n ^ d * n ^ (c * 2 ^ d) := pow_add _ _ _
      calc c * (n + 1) ^ d ≤ c * (2 ^ d * n ^ d) := Nat.mul_le_mul_left c h1
        _ = n ^ d * (c * 2 ^ d) := by ring
        _ ≤ n ^ d * n ^ (c * 2 ^ d) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ n ^ (d + c * 2 ^ d) + (d + c * 2 ^ d) := by rw [h4]; omega

theorem pb_of_le_pow_add {f : ℕ → ℕ} {a : ℕ} (h : ∀ n, f n ≤ n ^ a + a) :
    PolynomiallyBounded f := by
  refine polynomiallyBounded_iff_le.2 ⟨a + 1, a, fun n => (h n).trans ?_⟩
  have h1 : n ^ a ≤ (n + 1) ^ a := Nat.pow_le_pow_left (by omega) a
  have h2 : 1 ≤ (n + 1) ^ a := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem pow_add_mono {a b : ℕ} (hab : a ≤ b) (n : ℕ) : n ^ a + a ≤ n ^ b + b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · rfl
      · simp [Nat.zero_pow hb]; omega
    · simp [Nat.zero_pow ha, Nat.zero_pow (lt_of_lt_of_le ha hab)]; omega
  · have := Nat.pow_le_pow_right hn hab
    omega

/-! ### The classes agree on families with variables `Fin (vars n)` -/

/-- A cslib family as a lab family. -/
def toLab {K : Type u} [CommSemiring K] (f : PolynomialFamily K) : Lab.Family K :=
  { vars := fun n => Fin (f.vars n), poly := f.poly }

theorem mem_labVP_iff {K : Type u} [CommSemiring K] (f : PolynomialFamily K) :
    toLab f ∈ Lab.VP K ↔ f ∈ VP K := by
  rw [mem_VP_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨pb_of_le_pow_add (a := a) fun n => by
        have h := (ha n).1
        rwa [show Fintype.card ((toLab f).vars n) = f.vars n from Fintype.card_fin _] at h,
      pb_of_le_pow_add (a := a) fun n => (ha n).2.1⟩, fun n => n ^ a + a,
      pb_of_le_pow_add (a := a) fun n => le_rfl, fun n => labComputes_iff.1 (ha n).2.2⟩
  · rintro ⟨⟨hv, hd⟩, b, hb, hc⟩
    obtain ⟨a₁, h₁⟩ := le_pow_add_of_pb hv
    obtain ⟨a₂, h₂⟩ := le_pow_add_of_pb hd
    obtain ⟨a₃, h₃⟩ := le_pow_add_of_pb hb
    refine ⟨max a₁ (max a₂ a₃), fun n => ⟨?_, ?_, ?_⟩⟩
    · rw [show Fintype.card ((toLab f).vars n) = f.vars n from Fintype.card_fin _]
      exact (h₁ n).trans (pow_add_mono (le_max_left _ _) n)
    · exact (h₂ n).trans (pow_add_mono (le_trans (le_max_left _ _) (le_max_right _ _)) n)
    · exact labComputes_iff.2 ((hc n).mono ((h₃ n).trans
        (pow_add_mono (le_trans (le_max_right _ _) (le_max_right _ _)) n)))

/-- Lab `VP` is invariant under renaming the variables along equivalences. -/
theorem labVP_of_equiv {K : Type u} [CommSemiring K] (f₁ f₂ : Lab.Family K)
    (e : ∀ n, f₁.vars n ≃ f₂.vars n) (he : ∀ n, f₂.poly n = rename (e n) (f₁.poly n))
    (h : f₁ ∈ Lab.VP K) : f₂ ∈ Lab.VP K := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ⟨?_, ?_, ?_⟩⟩
  · rw [← Fintype.card_congr (e n)]; exact (ha n).1
  · rw [he]; exact (totalDegree_rename_le _ _).trans (ha n).2.1
  · rw [he]; exact labComputes_iff.2 ((labComputes_iff.1 (ha n).2.2).rename _)

/-- The Boolean sums agree. -/
theorem booleanSum_eq_lab {K : Type u} [CommSemiring K] {n m : ℕ}
    (P : MvPolynomial (Fin (n + m)) K) :
    booleanSum m P = ∑ e : Fin m → Bool,
      aeval (Sum.elim X fun i => if e i then 1 else 0) (rename finSumFinEquiv.symm P) := by
  rw [booleanSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [projection, aeval_rename]
  have hρ : (fun i => Sum.elim X (fun a => C a) (booleanAssignment e i)) =
      ((Sum.elim X fun i => if e i then 1 else 0) ∘ finSumFinEquiv.symm :
        Fin (n + m) → MvPolynomial (Fin n) K) := by
    funext j
    induction j using Fin.addCases with
    | left i => simp [booleanAssignment]
    | right i => cases h : e i <;> simp [booleanAssignment, h]
  rw [hρ]

theorem mem_labVNP_of_mem_VNP {K : Type u} [CommSemiring K] {f : PolynomialFamily K}
    (hf : f ∈ VNP K) : toLab f ∈ Lab.VNP K := by
  obtain ⟨m, g, hg, hfg⟩ := hf
  refine ⟨m, fun n => rename finSumFinEquiv.symm (g n), ?_, fun n => ?_⟩
  · exact labVP_of_equiv (toLab ⟨fun n => f.vars n + m n, g⟩) _
      (fun n => finSumFinEquiv.symm) (fun n => rfl) ((mem_labVP_iff _).2 hg)
  · exact (hfg n).trans (booleanSum_eq_lab (g n))

theorem labVP_subset_labVNP {K : Type u} [CommSemiring K] : Lab.VP K ⊆ Lab.VNP K := by
  rintro f ⟨a, ha⟩
  refine ⟨fun _ => 0, fun n => rename Sum.inl (f.poly n), ⟨a, fun n => ⟨?_, ?_, ?_⟩⟩, fun n => ?_⟩
  · simpa using (ha n).1
  · exact (totalDegree_rename_le _ _).trans (ha n).2.1
  · exact labComputes_iff.2 ((labComputes_iff.1 (ha n).2.2).rename _)
  · rw [Fintype.sum_unique, aeval_rename]
    conv_lhs => rw [← aeval_X_left_apply (f.poly n)]
    rfl

/-- **The lab's `Separation` follows from cslib's `VP_ssubset_VNP`** through the class bridge. -/
theorem lab_separation : Lab.Separation.{u} := fun F _ =>
  ⟨labVP_subset_labVNP, fun h => (VP_ssubset_VNP F).2 fun f hf =>
    (mem_labVP_iff f).1 (h (mem_labVNP_of_mem_VNP hf))⟩

theorem mem_VNP_of_mem_labVNP {K : Type u} [CommSemiring K] {f : PolynomialFamily K}
    (hf : toLab f ∈ Lab.VNP K) : f ∈ VNP K := by
  obtain ⟨r, g, hg, hfg⟩ := hf
  let g' : ∀ n, MvPolynomial (Fin (f.vars n) ⊕ Fin (r n)) K := g
  have hfg' : ∀ n, f.poly n =
      ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g' n) := hfg
  refine ⟨r, fun n => rename finSumFinEquiv (g' n), ?_, fun n => ?_⟩
  · refine (mem_labVP_iff _).1 (labVP_of_equiv _ _ (fun n => finSumFinEquiv) (fun n => rfl) hg)
  · have h1 : rename finSumFinEquiv.symm (rename finSumFinEquiv (g' n)) = g' n := by
      rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
    rw [booleanSum_eq_lab, h1]
    exact hfg' n

/-- On families with variables `Fin (vars n)`, cslib's classes are exactly the lab's. -/
theorem classes_agree {K : Type u} [CommSemiring K] (f : PolynomialFamily K) :
    (f ∈ VP K ↔ toLab f ∈ Lab.VP K) ∧ (f ∈ VNP K ↔ toLab f ∈ Lab.VNP K) :=
  ⟨(mem_labVP_iff f).symm, mem_labVNP_of_mem_VNP, mem_VNP_of_mem_labVNP⟩

/-- The lab's `hc`, renamed to row-major variables, is cslib's `hcFamily` member. -/
theorem rename_lab_hc (F : Type u) [Field F] (m : ℕ) :
    rename finProdFinEquiv (Lab.hc F m) = (hcFamily F).poly m := by
  classical
  simp only [Lab.hc, hcFamily, Matrix.hamiltonianCycleSum, map_sum, map_prod, rename_X,
    genericMatrix, Matrix.of_apply]

/-- The lab's `perm`, renamed to row-major variables, is cslib's `permFamily` member. -/
theorem rename_lab_perm (F : Type u) [Field F] (m : ℕ) :
    rename finProdFinEquiv (Lab.perm F m) = (permFamily F).poly m := by
  simp only [Lab.perm, permFamily, Matrix.permanent, map_sum, map_prod, rename_X,
    genericMatrix, Matrix.of_apply]

/-- **cslib's Theorem M.3 implies the lab's `MainTheorem`**, with `c = 1 / 1600²`. -/
theorem lab_mainTheorem : Lab.MainTheorem.{u} := by
  refine ⟨1 / 1600 ^ 2, by positivity, fun p => ?_⟩
  by_cases hp : p = 0 ∨ p.Prime
  · obtain ⟨m₀, h⟩ := size_gt_of_charP.{u} p hp
    refine ⟨m₀, fun F _ _ m hm s => ⟨fun hs => ?_, fun hp2 hs => ?_⟩⟩
    · have h1 := (computedWithin_of_labComputes hs).rename finProdFinEquiv
      rw [rename_lab_hc] at h1
      have := (h F m hm s).1 h1
      unfold Lab.Beyond
      rwa [one_div_mul_eq_div]
    · have h1 := (computedWithin_of_labComputes hs).rename finProdFinEquiv
      rw [rename_lab_perm] at h1
      have := (h F m hm s).2 hp2 h1
      unfold Lab.Beyond
      rwa [one_div_mul_eq_div]
  · exact ⟨0, fun F _ _ => absurd (CharP.char_is_prime_or_zero F p).symm hp⟩

end Bridge

end PNP.VPVNP

#print axioms PNP.VPVNP.Bridge.lab_mainTheorem
#print axioms PNP.VPVNP.Bridge.lab_separation
#print axioms PNP.VPVNP.Bridge.classes_agree
#print axioms PNP.VPVNP.Bridge.labComputes_iff

/-!
# Statement guard for the E^NP circuit lower bounds (audit pins, cslib-frontier 6a7b771)

Pins, in the style of `PNP/CookContract.lean`, for
`Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity` (OpenAI ETH paper, Corollary 1.4)
and the building blocks of `Cslib.Complexity.exists_mem_ENP_forall_not_mem_SIZE_linear`
(Corollary C.1; its module `ENPLinearSize` is not built at this pin, so its own type is pinned
through the two theorems its one-line proof applies). Every `example` compiles only while the named
theorem keeps its type (up to definitional equality; one syntactic guard too) and every pinned
definition keeps its body (by `rfl`). This file adds no theorems.
-/

namespace PNP.ENPContract

open Cslib Cslib.Circuits

/-! ## The audited statements -/

-- Corollary 1.4 (Quantitative.lean:184): one language in E^NP and one c > 0 such that, for
-- infinitely many n, every fan-in-2 circuit for its length-n slice has > c n √(ln n) gates.
example : ∃ L : Language Bool,
    (L : Set (List Bool)) ∈ Cslib.Complexity.ENP Turing.MultiTapeTM.encBits ∧
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop, c * n * Real.sqrt (Real.log n) <
        complexity (fullInterpretation (k := 2)) (single (L.slice n)) :=
  Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity

-- The same type, compared syntactically (alpha-equivalence), not only up to unfolding.
open Lean Elab Command Term in
run_cmd do
  let c ← getConstInfo ``Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity
  let e ← liftTermElabM do
    let e ← elabTerm (← `(∃ L : Language Bool,
      (L : Set (List Bool)) ∈ Cslib.Complexity.ENP Turing.MultiTapeTM.encBits ∧
        ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop, c * n * Real.sqrt (Real.log n) <
          Cslib.Circuits.complexity (Cslib.Circuits.fullInterpretation (k := 2))
            (Cslib.Circuits.single (L.slice n)))) (some (mkSort Level.zero))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  unless c.type == e do
    throwError "the type of exists_mem_ENP_frequently_lt_circuitComplexity changed"

-- Corollary C.1, through the two theorems its proof applies (ENPLinearSize.lean:79-82).
example : (∀ H ∈ Cslib.Complexity.NTIME Turing.MultiTapeTM.encBits (fun n => 2 ^ n),
      Nonempty (Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction H)) →
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ Cslib.Complexity.ENP Turing.MultiTapeTM.encBits ∧
      ∀ C : ℕ, L ∉ Cslib.Circuits.Boolean.SIZE (fun n => C * n + C) :=
  Cslib.Complexity.AlgorithmsToLowerBounds.exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction
example : ∀ {H : Set (List Bool)}, H ∈ Cslib.Complexity.NTIME Turing.MultiTapeTM.encBits
    (fun n => 2 ^ n) → Nonempty (Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction H) :=
  @Cslib.Complexity.AlgorithmsToLowerBounds.nonempty_linearReduction
example : ∃ L : Language Bool,
    (L : Set (List Bool)) ∈ Cslib.Complexity.ENP Turing.MultiTapeTM.encBits ∧
      ∀ C : ℕ, L ∉ Cslib.Circuits.Boolean.SIZE (fun n => C * n + C) :=
  Cslib.Complexity.AlgorithmsToLowerBounds.exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction
    fun _ hH => Cslib.Complexity.AlgorithmsToLowerBounds.nonempty_linearReduction hH
-- The named theorem exists_mem_ENP_forall_not_mem_SIZE_linear is in unbuilt ENPLinearSize.

/-! ## E^NP: the class, the oracle machine, the oracle class -/

example : Turing.MultiTapeTM.encBits = Function.Embedding.refl (List Bool) := rfl

example : @Cslib.Complexity.ENP = fun {α : Type} (enc : α ↪ List Bool) =>
    ⋃ A ∈ Cslib.Complexity.NP Turing.MultiTapeTM.encBits, Cslib.Complexity.EWithOracle A enc := rfl

example : @Cslib.Complexity.EWithOracle = fun {α : Type} (A : Set (List Bool))
    (enc : α ↪ List Bool) => {L : Set α | ∃ f : α → Bool,
      Cslib.Complexity.ComputableInExpTimeWithOracle A f enc Cslib.Encoding.encBool ∧
        ∀ a, a ∈ L ↔ f a = true} := rfl

example : @Cslib.Complexity.ComputableInExpTimeWithOracle = fun {α β : Type}
    (A : Set (List Bool)) (f : α → β) (input : α ↪ List Bool) (output : β ↪ List Bool) =>
    ∃ program : α → Cslib.Complexity.WordQueryComp Unit β,
      Cslib.Probability.IsOracleExpTimeOn input output
          (fun a => Cslib.OracleComp.interpret Cslib.ProbOracleComp.query (program a)) ∧
        ∀ a, Cslib.OracleComp.interpret (m := Id) (Cslib.Complexity.languageOracle A) (program a) =
          f a := rfl

-- One finite-control machine, one clock c * 2 ^ (d * n), same joint law with every stateful oracle.
example : @Cslib.Probability.IsOracleExpTimeOn = fun {Operation α β : Type} [DecidableEq Operation]
    (input : α ↪ List Bool) (output : β ↪ List Bool)
    (program : α → Cslib.Probability.WordOracleComp Operation β) =>
    Finite Operation ∧ ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : Turing.MultiTapePTM k Bool Control Operation) (c d : ℕ),
      ∀ a (State : Type) (oracle : Operation × List Bool → StateT State PMF (List Bool)) s,
        Cslib.ProbOracleComp.runWith oracle (output <$> program a) s =
        Cslib.ProbOracleComp.runWith oracle
          (machine.runOracle (c * 2 ^ (d * (input a).length)) (input a)) s := rfl

example : @Turing.MultiTapePTM.runOracle = fun {k : ℕ} {Symbol State Operation : Type}
    [DecidableEq Operation] (machine : Turing.MultiTapePTM k Symbol State Operation) (fuel : ℕ)
    (input : List Symbol) =>
    machine.run (Cslib.ProbOracleComp.sample (Cslib.ProbComp.uniform Bool))
      (fun op word => Cslib.ProbOracleComp.query (op, word)) fuel input := rfl

example : @Cslib.Complexity.languageOracle = fun {Operation : Type} (A : Set (List Bool))
    (q : Operation × List Bool) => [@decide (q.2 ∈ A) (Classical.propDecidable _)] := rfl

example : Cslib.Complexity.WordQueryComp = fun (Operation β : Type) =>
    Cslib.OracleComp (fun _ : Operation × List Bool => List Bool) β := rfl

example : @Cslib.Complexity.NP = fun {α : Type} (enc : α ↪ List Bool) =>
    {A : Set α | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      Turing.MultiTapeTM.ComputableInPolyTime V
          (Cslib.Encoding.encProd enc Turing.MultiTapeTM.encBits) Cslib.Encoding.encBool ∧
        Cslib.Complexity.IsVerifier enc p V A} := rfl

example : @Cslib.Complexity.IsVerifier = fun {α : Type} (enc : α ↪ List Bool) (p : Polynomial ℕ)
    (V : α × List Bool → Bool) (A : Set α) =>
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true := rfl

-- The oracle class is Cook's NP on bit strings (through the project's kernel-checked bridge).
example : (Cslib.Complexity.NP Turing.MultiTapeTM.encBits : Set (Set (List Bool))) =
    PNP.Cook.NP Bool := by
  rw [← PNP.Cook.NPClass_eq, PNP.NPBridge.NPClass_eq_cslibNP]
  rfl

/-! ## The measure: slices, single outputs, least gate count -/

example : @Language.slice Bool = fun (L : Language Bool) (n : ℕ) (x : Fin n → Bool) =>
    @decide (List.ofFn x ∈ L) (Classical.propDecidable _) := rfl

example (n : ℕ) (f : (Fin n → Bool) → Bool) : single f = fun x (_ : Fin 1) => f x := rfl

example {σ : Signature.{0}} {U : Type} {n m : ℕ} (I : Interpretation σ U) [I.IsComplete]
    (f : (Fin n → U) → Fin m → U) : complexity I f = complexityOn I Set.univ f := rfl

example {σ : Signature.{0}} {U : Type} {n m : ℕ} (I : Interpretation σ U) [I.IsComplete]
    (S : Set (Fin n → U)) (f : (Fin n → U) → Fin m → U) :
    complexityOn I S f = (ecomplexityOn I S f).untop ecomplexityOn_ne_top := rfl

example {σ : Signature.{0}} {U : Type} {n m : ℕ} (I : Interpretation σ U)
    (S : Set (Fin n → U)) (f : (Fin n → U) → Fin m → U) :
    ecomplexityOn I S f = ⨅ c : {c : Circuit σ n m // c.ComputesOn I S f}, (c.val.size : ℕ∞) :=
  rfl

-- Completeness is a Prop-class with this one field (so the instance choice is irrelevant).
example {σ : Signature.{0}} {U : Type} (I : Interpretation σ U) :
    (∀ {n : ℕ} (f : (Fin n → U) → U), ∃ c : Circuit σ n 1, c.Computes I (single f)) →
      I.IsComplete := @Interpretation.IsComplete.mk σ U I

/-! ## The full binary basis: every 2-ary function and every constant, one gate each -/

example : (fullSignature 2 Bool).Op = FullOp 2 Bool := rfl
example (f : (Fin 2 → Bool) → Bool) : (fullSignature 2 Bool).Arity (FullOp.fn f) = 2 := rfl
example (b : Bool) : (fullSignature 2 Bool).Arity (FullOp.con b) = 0 := rfl
example (f : (Fin 2 → Bool) → Bool) (t : Fin 2 → Bool) :
    fullInterpretation (k := 2) (FullOp.fn f) t = f t := rfl
example (b : Bool) (t : Fin 0 → Bool) : fullInterpretation (k := 2) (FullOp.con b) t = b := rfl
-- FullOp has exactly these two constructors (its case analysis has exactly two branches).
example : ∀ {k : ℕ} {Carrier : Type} {motive : FullOp k Carrier → Sort 1} (t : FullOp k Carrier),
    (∀ f : (Fin k → Carrier) → Carrier, motive (FullOp.fn f)) →
    (∀ c : Carrier, motive (FullOp.con c)) → motive t := @FullOp.casesOn

/-! ## Circuits: straight-line programs, size = number of gates, inputs and outputs free -/

example : ∀ {σ : Signature.{0}} {inputCount outputCount size : ℕ},
    Program σ inputCount size → (Fin outputCount → Wire inputCount size) →
      Circuit σ inputCount outputCount := @Circuit.mk
example : ∀ {σ : Signature.{0}} {inputCount gateCount : ℕ} (op : σ.Op),
    (Fin (σ.Arity op) → Wire inputCount gateCount) → Line σ inputCount gateCount := @Line.mk
example : ∀ {σ : Signature.{0}} {inputCount : ℕ}
    {motive : (g : ℕ) → Program σ inputCount g → Sort 1}
    {g : ℕ} (t : Program σ inputCount g), motive 0 Program.empty →
    (∀ {gateCount : ℕ} (p : Program σ inputCount gateCount) (line : Line σ inputCount gateCount),
      motive (gateCount + 1) (p.gate line)) → motive g t := @Program.casesOn
example : ∀ {inputCount gateCount : ℕ} {motive : Wire inputCount gateCount → Sort 1}
    (t : Wire inputCount gateCount), (∀ i : Fin inputCount, motive (Wire.input i)) →
    (∀ j : Fin gateCount, motive (Wire.gate j)) → motive t := @Wire.casesOn

example {σ : Signature.{0}} {U : Type} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ U)
    (f : (Fin n → U) → Fin m → U) : c.Computes I f = ∀ x, c.eval I x = f x := rfl
example {σ : Signature.{0}} {U : Type} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ U)
    (S : Set (Fin n → U)) (f : (Fin n → U) → Fin m → U) :
    c.ComputesOn I S f = Set.EqOn (c.eval I) f S := rfl
example {σ : Signature.{0}} {U : Type} {n m : ℕ} (c : Circuit σ n m) (I : Interpretation σ U)
    (x : Fin n → U) : c.eval I x = c.program.trace I x ∘ c.outputs := rfl
example {σ : Signature.{0}} {U : Type} {n g : ℕ} (p : Program σ n g) (I : Interpretation σ U)
    (x : Fin n → U) : p.trace I x = Wire.elim x (p.eval I x) := rfl
example {σ : Signature.{0}} {U : Type} {n g : ℕ} (line : Line σ n g) (I : Interpretation σ U)
    (inputs : Fin n → U) (gates : Fin g → U) :
    line.eval I inputs gates = I line.op (Wire.elim inputs gates ∘ line.wires) := rfl
example {σ : Signature.{0}} {U : Type} {n : ℕ} (I : Interpretation σ U) (x : Fin n → U) :
    (Program.empty : Program σ n 0).eval I x = Fin.elim0 := rfl
example {σ : Signature.{0}} {U : Type} {n g : ℕ} (p : Program σ n g) (line : Line σ n g)
    (I : Interpretation σ U) (x : Fin n → U) :
    (p.gate line).eval I x = Fin.lastCases (line.eval I x (p.eval I x)) (p.eval I x) := rfl
example {n g : ℕ} {α : Type} (inputs : Fin n → α) (gates : Fin g → α) (i : Fin n) :
    Wire.elim inputs gates (Wire.input i) = inputs i := rfl
example {n g : ℕ} {α : Type} (inputs : Fin n → α) (gates : Fin g → α) (j : Fin g) :
    Wire.elim inputs gates (Wire.gate j) = gates j := rfl

/-! ## Corollary C.1's class: De Morgan circuits of size at most s n at every length -/

example : Cslib.Circuits.Boolean.SIZE = fun (s : ℕ → ℕ) => {L : Language Bool |
    ∀ n, complexity Cslib.Circuits.Boolean.interpretation (single (L.slice n)) ≤ s n} := rfl
example (b : Bool) (x : Fin 0 → Bool) :
    Cslib.Circuits.Boolean.interpretation (.const b) x = b := rfl
example (x : Fin 1 → Bool) : Cslib.Circuits.Boolean.interpretation .not x = !x 0 := rfl
example (x : Fin 2 → Bool) : Cslib.Circuits.Boolean.interpretation .and x = (x 0 && x 1) := rfl
example (x : Fin 2 → Bool) : Cslib.Circuits.Boolean.interpretation .or x = (x 0 || x 1) := rfl
example : Fintype.card Cslib.Circuits.Boolean.Op = 5 := rfl

end PNP.ENPContract
