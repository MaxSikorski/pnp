/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CslibBridge
public import PNP.Sanity
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy

/-!
# A language outside P, and the remaining `InP` mutation kills

cslib-frontier proves the time hierarchy's diagonal argument (Arora and Barak, Theorem 3.1):
`Cslib.Complexity.diagonal_notMem_P` says the diagonal language (a machine-description input is in
it when that machine, run for `2 ^ n` steps, does not accept it) is not in its `P`. Our `PClass`
equals its `P` (`PClass_eq_cslibP`), so the diagonal language is outside our `PClass` too.

That finishes the mutation tests for `InP`: four broken definitions let in every language
(`Mutants.lean`), so each of them differs from the real `PClass`. With `Sanity.lean`
(merged-input mutant) all five `InP` mutants are now proved different from the real definition.

The two `InNP` mutants are separated in `OutsideNP.lean`. Nothing here is about P vs NP. The
diagonal language is decidable in exponential time; that P ≠ EXP is a classical theorem, not news.
-/

@[expose] public section

namespace PNP.OutsideP

open Cslib.Complexity PNP.Mutants

/-- Our identity encoding is cslib-frontier's `encBits`. -/
theorem encId_eq_encBits : CslibBridge.encId = Turing.MultiTapeTM.encBits := rfl

/-- The time-hierarchy diagonal language. -/
def diagonalLang : Language Bool := {x | diagonal x = true}

/-- **A language outside our P.** -/
theorem diagonalLang_notMem_PClass : diagonalLang ∉ PClass := by
  rw [CslibBridge.PClass_eq_cslibP, encId_eq_encBits]
  exact diagonal_notMem_P

/-- So `PClass` is not every language. -/
theorem PClass_ne_univ : PClass ≠ Set.univ := fun h =>
  diagonalLang_notMem_PClass (h ▸ Set.mem_univ _)

/-! ## The four `InP` mutants that let in every language each differ from the real `PClass` -/

theorem PClass_ne_noMachine : PClass ≠ {L | InP_noMachine L} := fun h =>
  diagonalLang_notMem_PClass (h ▸ InP_noMachine_all _)

theorem PClass_ne_onlyIf : PClass ≠ {L | InP_onlyIf L} := fun h =>
  diagonalLang_notMem_PClass (h ▸ InP_onlyIf_all _)

theorem PClass_ne_perInput : PClass ≠ {L | InP_perInput L} := fun h =>
  diagonalLang_notMem_PClass (h ▸ InP_perInput_all _)

theorem PClass_ne_forgetfulOutput : PClass ≠ {L | InP_forgetfulOutput L} := fun h =>
  diagonalLang_notMem_PClass (h ▸ InP_forgetfulOutput_all _)

end PNP.OutsideP
