/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.OutsideNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
public import Mathlib.Computability.Halting

/-!
# Decidability of P and NP

The inclusion of NP in EXP supplies a deterministic machine and a time bound for it.
Both the bound and the operation of running the machine for a specified number of steps
are primitive recursive. For an undecidable language, a word of length `n` asks whether
the program with number `n` halts on input 0; the halting problem reduces to it by writing
each program number in unary.
-/

@[expose] public section

namespace PNP.Decidable

open Turing.MultiTapeTM

/-- A primitive recursive function decides membership in every language in our NP. -/
theorem primrecPred_of_mem_NPClass {L : Language Bool} (hL : L ∈ NPClass) :
    PrimrecPred (· ∈ L) := by
  rw [NPBridge.NPClass_eq_cslibNP] at hL
  obtain ⟨d, a, b, _, _, _, _, tm, htm⟩ :=
    Cslib.Complexity.mem_EXP_iff.mp (Cslib.Complexity.NP_subset_EXP hL)
  let clock (w : List Bool) := a * 2 ^ w.length ^ d + b
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hclock : Primrec clock := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (.const a)
      (hpow.comp (.const 2) (hpow.comp Primrec.list_length (.const d)))) (.const b)
  apply (Primrec.eq.comp (tm.primrec_runFor.comp Primrec.id hclock) (.const (some [true]))).of_eq
  intro w
  have hout : tm.runFor w (clock w) = some [indicator L w] :=
    tm.mem_runFor_iff.mpr ((htm w).runFrom_of_le le_rfl)
  simp [hout, indicator]
  rfl

/-- A primitive recursive function decides membership in every language in our P. -/
theorem primrecPred_of_mem_PClass {L : Language Bool} (hL : L ∈ PClass) :
    PrimrecPred (· ∈ L) :=
  primrecPred_of_mem_NPClass (OutsideNP.PClass_subset_NPClass hL)

/-- Every language in our P has a computable Boolean membership test. -/
theorem computablePred_of_mem_PClass {L : Language Bool} (hL : L ∈ PClass) :
    ComputablePred (· ∈ L) :=
  (primrecPred_of_mem_PClass hL).computablePred

/-- Every language in our NP has a computable Boolean membership test. -/
theorem computablePred_of_mem_NPClass {L : Language Bool} (hL : L ∈ NPClass) :
    ComputablePred (· ∈ L) :=
  (primrecPred_of_mem_NPClass hL).computablePred

/-- Some language of bit strings has no computable Boolean membership test. -/
theorem exists_not_computablePred : ∃ L : Language Bool, ¬ ComputablePred (· ∈ L) := by
  let L : Language Bool := {w | ((Denumerable.ofNat Nat.Partrec.Code w.length).eval 0).Dom}
  refine ⟨L, fun hL => ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ?_ hL)⟩
  refine ⟨fun c => encUnary (Encodable.encode c), computable_encUnary.comp Primrec.encode.to_comp,
    fun c => ?_⟩
  change (c.eval 0).Dom ↔
    ((Denumerable.ofNat Nat.Partrec.Code (encUnary (Encodable.encode c)).length).eval 0).Dom
  simp

end PNP.Decidable
