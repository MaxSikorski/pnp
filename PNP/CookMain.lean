/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookP
public import PNP.CookNPBroad
public import PNP.CookNPSub
public import PNP.CookNPSup
public import PNP.NPBridge
public import PNP.Inherited

/-!
# Our P vs NP statement is Cook's (bridge step S10)

* `mem_NP_iff_cslib`: Cook's NP over a finite alphabet is cslib-frontier's NP (S8 and S9).
* `NPClass_eq`: our `NPClass` (Mathlib's multi-stack machines on bit strings) is Cook's `NP Bool`.
  `NPBridge.NPClass_eq_cslibNP` makes our class cslib-frontier's NP with each bit string encoded
  as itself. cslib-frontier's `bits_encList_polyTime` turns that encoding into the
  letter-by-letter one, and back, in polynomial time, and NP is closed under polynomial-time
  reductions (`PolyTimeReducible.mem_NP`), so both encodings give the same NP
  (`mem_cslibNP_encId_iff`). `mem_NP_iff_cslib` at `S = Bool` finishes.
* `PvsNP_iff`: our `PvsNP` holds exactly when Cook's does, for every finite alphabet at once.
  (→) Through Cook–Levin: `PvsNP` puts SAT in P, so cslib's P and NP agree for every encoding,
  and S7, S8, S9 carry that to Cook's classes over each alphabet (sizes 0 and 1 included).
  (←) Cook's statement over `Bool` is ours, by `PClass_eq` and `NPClass_eq`.
* `PvsNP_iff_broad`: the same with Cook's NP as he wrote it (`NPBroad`, up to the two harmless
  differences listed there).
* `PvsNP_iff_literal`: the same with Cook's own quantifier, alphabets with at least two letters.

What is proved and what is not (2026-12-08): every bridge step, S1 to S10, is fully proved, with
no placeholder proof, and `#print axioms` of `PvsNP_iff`, `PvsNP_iff_broad` and
`PvsNP_iff_literal` shows only `propext`, `Classical.choice` and `Quot.sound`. This proves that
our statement is Cook's, in his model as `Cook.lean` writes it down. Not proved here: the remarks
in `Cook.lean` that a one-way tape (choice 1) and a start state that halts at once (choice 8)
change nothing, and that an empty certificate alphabet adds nothing (`NPBroad`).
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Encoding Cslib.Turing

/-- Cook's NP over a finite alphabet is cslib-frontier's NP with words encoded letter by
letter. -/
theorem mem_NP_iff_cslib (S : Type) [Finite S] (L : Language S) :
    L ∈ NP S ↔ (L : Set (List S)) ∈ Cslib.Complexity.NP (encList (encFinite S)) :=
  ⟨NP_subset_cslibNP S L, cslibNP_subset_NP S L⟩

/-- Bit strings give the same cslib-frontier NP whether each is encoded as itself or letter by
letter: each encoding turns into the other in polynomial time (`bits_encList_polyTime`), and NP is
closed under polynomial-time reductions. -/
private theorem mem_cslibNP_encId_iff (A : Set (List Bool)) :
    A ∈ Cslib.Complexity.NP CslibBridge.encId ↔
      A ∈ Cslib.Complexity.NP (encList (encFinite Bool)) :=
  let ⟨hto, hfrom⟩ := bits_encList_polyTime (encFinite Bool)
  ⟨Cslib.Complexity.PolyTimeReducible.mem_NP ⟨_, hfrom, fun _ => Iff.rfl⟩,
    Cslib.Complexity.PolyTimeReducible.mem_NP ⟨_, hto, fun _ => Iff.rfl⟩⟩

/-- Our `NPClass` is Cook's NP over the two-letter alphabet `Bool`. -/
theorem NPClass_eq : PNP.NPClass = NP Bool :=
  NPBridge.NPClass_eq_cslibNP.trans <| Set.ext fun L =>
    (mem_cslibNP_encId_iff L).trans (mem_NP_iff_cslib Bool L).symm

/-- **The headline.** Our P vs NP statement (Mathlib's machines, bit strings) holds exactly when
Cook's holds, over every finite alphabet. -/
theorem PvsNP_iff : PNP.PvsNP ↔ Cook.PvsNP := by
  constructor
  · intro h S _
    have hall : ∀ {α : Type} (enc : α ↪ List Bool),
        Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
      (Cslib.Complexity.CookLevin.SAT_npComplete.mem_P_iff).mp
        (PNP.Inherited.PvsNP_iff_SAT_mem_P.mp h)
    ext L
    rw [mem_P_iff_cslib, mem_NP_iff_cslib, hall (encList (encFinite S))]
  · intro h
    unfold PNP.PvsNP
    rw [PClass_eq, NPClass_eq, h Bool]

/-- The headline with Cook's NP exactly as written (`NPBroad`): certificate letters may coincide
with input letters or with `#`, and the bound `|y| ≤ |w|^k` sits inside the existential, as in
Cook's text. Two harmless differences remain: `Σ₁` may be empty here (an empty-`Σ₁` witness
becomes one with `Σ₁ = Unit` mapped to `#`, with the same `A` and the same `L_R`; not proved in
this library), and `P` is `Cook.P`, with the modelling choices listed in `Cook.lean`. -/
theorem PvsNP_iff_broad : PNP.PvsNP ↔ ∀ (S : Type) [Finite S], P S = NPBroad S :=
  PvsNP_iff.trans ⟨fun h S _ => (h S).trans (NP_eq_NPBroad S),
    fun h S _ => (h S).trans (NP_eq_NPBroad S).symm⟩

/-- Cook's own quantifier: he asks for alphabets with at least two letters. Our `PvsNP_iff_broad`
covers every finite alphabet, sizes 0 and 1 included, which is stronger. -/
theorem PvsNP_iff_literal :
    PNP.PvsNP ↔ ∀ (S : Type) [Finite S], 2 ≤ Nat.card S → P S = NPBroad S := by
  refine ⟨fun h S _ _ => PvsNP_iff_broad.mp h S, fun h => ?_⟩
  unfold PNP.PvsNP
  rw [PClass_eq, NPClass_eq, h Bool (by simp), NP_eq_NPBroad]

end PNP.Cook
