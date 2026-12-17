/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.NPBridge
public import PNP.OutsideP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable

/-!
# P ⊆ NP, a language outside NP, and the `InNP` mutation kills

With both bridges in place (`PClass_eq_cslibP`, `NPClass_eq_cslibNP`), cslib-frontier's results
about its `P` and `NP` apply to ours:

* `PClass_subset_NPClass`: P ⊆ NP (cslib-frontier's `P_subset_NP`).
* `selfHalting_notMem_NPClass`: the self-halting problem (does the machine described by `w` halt
  on `w`?) is outside our NP, because NP ⊆ EXP, every EXP language is decidable, and this one is
  not (cslib-frontier's `NP_subset_EXP`, `isDecidable_of_mem_EXP`,
  `not_isDecidable_selfHaltingProblem`).
* The two `InNP` mutants from `Mutants.lean` let in every language, so each differs from the real
  `NPClass`. Together with `Sanity.lean` and `OutsideP.lean`, all seven mutants are now proved
  different from the real definitions.

What this does NOT prove: anything about whether P equals NP. P ⊆ NP and "the halting problem is
not in NP" are classical facts.
-/

@[expose] public section

namespace PNP.OutsideNP

open PNP.Mutants

/-- **P ⊆ NP.** -/
theorem PClass_subset_NPClass : PClass ⊆ NPClass := by
  rw [CslibBridge.PClass_eq_cslibP, NPBridge.NPClass_eq_cslibNP]
  exact Cslib.Complexity.P_subset_NP

theorem empty_mem_NPClass : (∅ : Set (List Bool)) ∈ NPClass :=
  PClass_subset_NPClass empty_mem_PClass

theorem univ_mem_NPClass : (Set.univ : Set (List Bool)) ∈ NPClass :=
  PClass_subset_NPClass univ_mem_PClass

theorem headTrue_mem_NPClass : Sanity.headTrue ∈ NPClass :=
  PClass_subset_NPClass Sanity.headTrue_mem_PClass

/-- **A language outside our NP**: the self-halting problem. -/
theorem selfHalting_notMem_NPClass : Turing.MultiTapeTM.selfHaltingProblem ∉ NPClass := by
  intro h
  rw [NPBridge.NPClass_eq_cslibNP] at h
  exact Turing.MultiTapeTM.not_isDecidable_selfHaltingProblem
    (Cslib.Complexity.isDecidable_of_mem_EXP (Cslib.Complexity.NP_subset_EXP h))

theorem NPClass_ne_univ : NPClass ≠ Set.univ := fun h =>
  selfHalting_notMem_NPClass (h ▸ Set.mem_univ _)

/-! ## The two `InNP` mutants that let in every language each differ from the real `NPClass` -/

theorem NPClass_ne_noMachine : NPClass ≠ {L | InNP_noMachine L} := fun h =>
  selfHalting_notMem_NPClass (h ▸ InNP_noMachine_all _)

theorem NPClass_ne_perInput : NPClass ≠ {L | InNP_perInput L} := fun h =>
  selfHalting_notMem_NPClass (h ▸ InNP_perInput_all _)

end PNP.OutsideNP
