/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.NPBridge
public import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import PNP.OutsideP
import CslibFrontier.Computability.Complexity.Classes.Oracle.Collapse

/-!
# The empty oracle and the Baker–Gill–Solovay theorem

An oracle answers membership queries about a fixed language. Queries to the empty oracle always
return no. cslib-frontier's results for polynomial-time oracles let us identify its empty-oracle
classes with our P and NP. The oracle machines here are cslib-frontier's multi-tape machines.
-/

@[expose] public section

namespace PNP.Relativization

open Cslib.Complexity

/-- Our P is cslib-frontier's P relative to the empty oracle. -/
theorem PClass_eq_PWithOracle_empty :
    PClass = Cslib.Complexity.PWithOracle (∅ : Set (List Bool)) CslibBridge.encId := by
  rw [CslibBridge.PClass_eq_cslibP]
  exact (PWithOracle_eq_P empty_mem_P _).symm

/-- Our NP is cslib-frontier's NP relative to the empty oracle. -/
theorem NPClass_eq_NPWithOracle_empty :
    NPClass = Cslib.Complexity.NPWithOracle (∅ : Set (List Bool)) CslibBridge.encId := by
  rw [NPBridge.NPClass_eq_cslibNP]
  exact (NPWithOracle_eq_NP empty_mem_P _).symm

/-- Our P vs NP question is the empty-oracle case of cslib-frontier's relativized question. -/
theorem PvsNP_iff_empty_oracle :
    PvsNP ↔ Cslib.Complexity.PWithOracle (∅ : Set (List Bool)) CslibBridge.encId =
      Cslib.Complexity.NPWithOracle (∅ : Set (List Bool)) CslibBridge.encId := by
  rw [PvsNP, PClass_eq_PWithOracle_empty, NPClass_eq_NPWithOracle_empty]
  exact Iff.rfl

/-- **Baker–Gill–Solovay**: P and NP coincide with one oracle and differ with another. The usual
reading, not proved here: a proof that works for every oracle cannot settle our P vs NP question. -/
theorem baker_gill_solovay :
    (∃ A : Set (List Bool), Cslib.Complexity.PWithOracle A CslibBridge.encId =
        Cslib.Complexity.NPWithOracle A CslibBridge.encId) ∧
      ∃ B : Set (List Bool), Cslib.Complexity.PWithOracle B CslibBridge.encId ≠
        Cslib.Complexity.NPWithOracle B CslibBridge.encId := by
  rw [OutsideP.encId_eq_encBits]
  exact Cslib.Complexity.baker_gill_solovay

end PNP.Relativization
