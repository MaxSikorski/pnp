/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Conditional
public import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import PNP.OutsideP
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime

/-!
# Polynomial-size circuits and the polynomial hierarchy

Our P has polynomial-size circuits. If our NP also has polynomial-size circuits, Karp–Lipton
puts the entire polynomial hierarchy at its second level. The hardness hypothesis for the
Minimum Circuit Size Problem in `Conditional.lean` would rule out the circuit assumption on NP.
-/

@[expose] public section

namespace PNP.KarpLipton

open Cslib.Complexity

/-- **Karp–Lipton**: if every language in our NP has polynomial-size circuits, the polynomial
hierarchy collapses to its second level for every encoding. -/
theorem PH_eq_SigmaP_two_of_NPClass_subset_PPoly
    (h : NPClass ⊆ Cslib.Circuits.Boolean.PPolyOn CslibBridge.encId)
    {α : Type} (enc : α ↪ List Bool) :
    Cslib.Complexity.PH enc = Cslib.Complexity.SigmaP 2 enc := by
  rw [NPBridge.NPClass_eq_cslibNP, OutsideP.encId_eq_encBits] at h
  exact PH_eq_SigmaP_two_of_SAT (NP_subset_PPolyOn_iff_SAT.mp h)

/-- Every language in our P has polynomial-size circuits. -/
theorem PClass_subset_PPoly : PClass ⊆ Cslib.Circuits.Boolean.PPolyOn CslibBridge.encId := by
  rw [CslibBridge.PClass_eq_cslibP]
  exact Cslib.Circuits.Boolean.P_subset_PPolyOn

/-- The MCSP hardness hypothesis would rule out polynomial-size circuits for some language in
our NP. -/
theorem not_NPClass_subset_PPoly_of_MCSPHard (h : PNP.Conditional.MCSPHard) :
    ¬ NPClass ⊆ Cslib.Circuits.Boolean.PPolyOn CslibBridge.encId := by
  rw [NPBridge.NPClass_eq_cslibNP, OutsideP.encId_eq_encBits]
  exact Cslib.MCSP.not_NP_subset_PPoly_of_yesSet_hard h

end PNP.KarpLipton
