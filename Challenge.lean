/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Basic
public import PNP.Cook
public import Mathlib.Computability.Halting

/-!
# The statements to check, without their proofs

This file says what we claim and proves none of it. Each statement below ends in a gap on purpose.
The proofs are in the `PNP` library, under the same names. `lake comparator` checks that each proof
there proves the statement written here, with only the three standard axioms.
`lake comparator --help` lists what that check assumes, including a clean checkout and
dependencies you trust.

To know what the statements say, you read this file and the two files of ours that it imports:
`PNP/Basic.lean` (our P, NP and P vs NP) and `PNP/Cook.lean` (Cook's machines, his P and his NP).
Everything else the statements use comes from Mathlib. The proofs also use cslib and cslib-frontier,
and P ⊆ NP is carried over from there. You do not have to read any of the proofs.

The comparator cannot tell whether the definitions say what Cook meant. That part needs a reader.
None of these statements says whether P equals NP.

This file is not part of the `PNP` library, and no file there may import it.
-/

@[expose] public section

namespace PNP

/-- Our P vs NP question holds exactly when Cook's does, over every finite alphabet. -/
theorem Cook.PvsNP_iff : PNP.PvsNP ↔ Cook.PvsNP := by
  sorry

/-- Our P is Cook's P over the two-letter alphabet. -/
theorem Cook.PClass_eq : PNP.PClass = Cook.P Bool := by
  sorry

/-- Our NP is Cook's NP over the two-letter alphabet. -/
theorem Cook.NPClass_eq : PNP.NPClass = Cook.NP Bool := by
  sorry

/-- Swapping yes and no keeps a problem in our P. -/
theorem compl_mem_PClass {L : Language Bool} (h : L ∈ PClass) :
    {x : List Bool | x ∉ L} ∈ PClass := by
  sorry

/-- Every problem in our P is in our NP. -/
theorem OutsideNP.PClass_subset_NPClass : PClass ⊆ NPClass := by
  sorry

/-- Every problem in our NP has a decision procedure. -/
theorem Decidable.computablePred_of_mem_NPClass {L : Language Bool} (hL : L ∈ NPClass) :
    ComputablePred (· ∈ L) := by
  sorry

end PNP
