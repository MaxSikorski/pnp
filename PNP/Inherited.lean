/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.NPBridge
public import CslibFrontier.Computability.Complexity.Classes.Ladner
public import CslibFrontier.Computability.Complexity.Classes.NP.Image
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness

/-!
# Classic results about P vs NP, carried over to our statement

`NPBridge.PvsNP_iff_cslib` makes our `PvsNP` the same proposition as cslib-frontier's
`P encId = NP encId`. So their classic theorems now speak about our definitions:

* `PvsNP_iff_SAT_mem_P`: **P = NP exactly when SAT is in P** (Cook–Levin: SAT is NP-complete).
  SAT here is cslib-frontier's: CNF formulas over variables `ℕ`, encoded as bits by `encCNF`.
* `not_PvsNP_iff_SAT_notMem_P`: so a proof that P ≠ NP is the same as a proof that no
  polynomial-time machine decides SAT.
* `ladner`: **Ladner's theorem.** If P ≠ NP, some language is in NP, not in P, and not
  NP-complete (NP-complete in cslib-frontier's sense: polynomial-time many-one reductions).

What this does NOT prove: whether P equals NP. These are classical theorems (Cook 1971, Levin
1973, Ladner 1975), proved in cslib-frontier and now stated for our classes.
-/

@[expose] public section

namespace PNP.Inherited

open Cslib.Complexity Turing.MultiTapeTM

/-- Our `PvsNP`, as cslib-frontier's statement on `encBits`. -/
theorem PvsNP_iff_encBits : PvsNP ↔ P encBits = NP encBits :=
  NPBridge.PvsNP_iff_cslib

/-- **P = NP exactly when SAT is in P.** -/
theorem PvsNP_iff_SAT_mem_P : PvsNP ↔ SAT ∈ P encCNF := by
  rw [PvsNP_iff_encBits]
  constructor
  · intro h
    have himage : encCNF '' SAT ∈ P encBits := h ▸ image_SAT_mem_NP
    have hred : PolyTimeReducible encCNF encBits SAT (encCNF '' SAT) :=
      ⟨fun φ => encCNF φ, .of_eq fun _ => rfl, fun φ => (encCNF.injective.mem_set_image).symm⟩
    exact hred.mem_P himage
  · intro h
    exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P h encBits

/-- **P ≠ NP exactly when SAT is not in P.** -/
theorem not_PvsNP_iff_SAT_notMem_P : ¬ PvsNP ↔ SAT ∉ P encCNF :=
  not_congr PvsNP_iff_SAT_mem_P

/-- **Ladner's theorem**, for our classes: if P ≠ NP, some language is in NP, outside P, and not
NP-complete. -/
theorem ladner (h : ¬ PvsNP) :
    ∃ L : Language Bool, L ∈ NPClass ∧ L ∉ PClass ∧ ¬ NPComplete encBits L := by
  obtain ⟨L, hNP, hP, hC⟩ := Ladner.exists_NP_not_P_not_npComplete (enc := encBits)
    (fun he => h (PvsNP_iff_encBits.2 he))
  refine ⟨L, ?_, ?_, hC⟩
  · rw [NPBridge.NPClass_eq_cslibNP]
    exact hNP
  · rw [CslibBridge.PClass_eq_cslibP]
    exact hP

end PNP.Inherited
