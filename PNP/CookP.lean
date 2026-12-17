/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookToCslib
public import PNP.CslibToSingleTape
public import PNP.CookFromSingleTape
public import PNP.CslibBridge

/-!
# Cook's P is cslib-frontier's P, over every finite alphabet (bridge step S7)

* `mem_P_iff_cslib`: Cook's P over a finite alphabet `S` is cslib-frontier's P with words encoded
  letter by letter. S1 (`P_subset_cslibP`) gives ⊆; S5 then S6 give ⊇.
* `PClass_eq`: our `PClass` (Mathlib's multi-stack machines on bit strings) is Cook's `P Bool`.
  `CslibBridge.PClass_eq_cslibP` makes our class cslib-frontier's P with each bit string encoded
  as itself. cslib-frontier's `bits_encList_polyTime` turns that encoding into the
  letter-by-letter one, and back, in polynomial time, and P is closed under polynomial-time
  reductions, so both encodings give the same P (`mem_cslibP_encId_iff`). `mem_P_iff_cslib` at
  `S = Bool` finishes.

What is proved and what is not (2026-12-08): both theorems are fully proved, resting on
S5 (`exists_singleTape_of_mem_cslibP`, `CslibToSingleTape.lean`) and S6
(`mem_P_of_decidesByHeadInTime`, `CookFromSingleTape.lean`), both proved in their own files;
`#print axioms` of `mem_P_iff_cslib` and `PClass_eq` shows only the standard three. Nothing here is
about NP (that is S7b to S10, `CookNPBroad.lean` to `CookMain.lean`).
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Encoding Cslib.Turing

/-- **Bridge step S7.** Cook's P over a finite alphabet `S` is cslib-frontier's P with words
encoded letter by letter. -/
theorem mem_P_iff_cslib (S : Type) [Finite S] (L : Language S) :
    L ∈ P S ↔ (L : Set (List S)) ∈ Cslib.Complexity.P (encList (encFinite S)) :=
  ⟨P_subset_cslibP S L, fun h =>
    let ⟨_, _, _, tm, _, _, _, hι, hT, hd⟩ := exists_singleTape_of_mem_cslibP h
    mem_P_of_decidesByHeadInTime tm hι hT hd⟩

/-- Bit strings give the same cslib-frontier P whether each is encoded as itself or letter by
letter: each encoding turns into the other in polynomial time (`bits_encList_polyTime`), and P is
closed under polynomial-time reductions. -/
private theorem mem_cslibP_encId_iff (A : Set (List Bool)) :
    A ∈ Cslib.Complexity.P CslibBridge.encId ↔
      A ∈ Cslib.Complexity.P (encList (encFinite Bool)) :=
  let ⟨hto, hfrom⟩ := bits_encList_polyTime (encFinite Bool)
  ⟨Cslib.Complexity.PolyTimeReducible.mem_P ⟨_, hfrom, fun _ => Iff.rfl⟩,
    Cslib.Complexity.PolyTimeReducible.mem_P ⟨_, hto, fun _ => Iff.rfl⟩⟩

/-- Our `PClass` is Cook's P over the two-letter alphabet `Bool`. -/
theorem PClass_eq : PNP.PClass = P Bool :=
  CslibBridge.PClass_eq_cslibP.trans <| Set.ext fun L =>
    (mem_cslibP_encId_iff L).trans (mem_P_iff_cslib Bool L).symm

end PNP.Cook
