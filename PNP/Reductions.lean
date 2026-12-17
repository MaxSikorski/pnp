/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.NPBridge
public import CslibFrontier.Computability.Complexity.Reduction

/-!
# Polynomial-time reductions on bit strings

A reduction computes a new bit string in polynomial time and preserves the answer to the
membership question. The bridge to cslib-frontier lets us use its closure results for P and NP.
-/

@[expose] public section

namespace PNP.Reductions

/-- A polynomial-time Mathlib TM2 machine computes `f` with `x ∈ L` exactly when `f x ∈ L'`
(membership is preserved in both directions). -/
def PolyReducible (L L' : Language Bool) : Prop :=
  ∃ f : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime listBoolEnc.encode listBoolEnc.encode f) ∧
    ∀ x, x ∈ L ↔ f x ∈ L'

/-- Our reductions are exactly cslib-frontier's on bit strings. -/
theorem polyReducible_iff_cslib {L L' : Language Bool} :
    PolyReducible L L' ↔
      Cslib.Complexity.PolyTimeReducible CslibBridge.encId CslibBridge.encId L L' := by
  refine exists_congr fun f => and_congr_left fun _ => ?_
  rw [Turing.MultiTapeTM.computableInPolyTime_iff_tm2]
  constructor
  · rintro ⟨h⟩
    obtain ⟨h', hfin, -⟩ := FiniteAlphabet.exists_finite_alphabets h
    exact ⟨h', hfin⟩
  · rintro ⟨h, -⟩
    exact ⟨h⟩

/-- Every language reduces to itself by leaving the input word unchanged. -/
theorem PolyReducible.refl (L : Language Bool) : PolyReducible L L :=
  polyReducible_iff_cslib.mpr (Cslib.Complexity.PolyTimeReducible.refl CslibBridge.encId L)

/-- Applying two polynomial-time reductions in succession gives a polynomial-time reduction. -/
theorem PolyReducible.trans {L₁ L₂ L₃ : Language Bool} (h₁ : PolyReducible L₁ L₂)
    (h₂ : PolyReducible L₂ L₃) : PolyReducible L₁ L₃ :=
  polyReducible_iff_cslib.mpr ((polyReducible_iff_cslib.mp h₁).trans
    (polyReducible_iff_cslib.mp h₂))

/-- The same function reduces the complements of the two languages. -/
theorem PolyReducible.compl {L L' : Language Bool} (h : PolyReducible L L') :
    PolyReducible Lᶜ L'ᶜ :=
  polyReducible_iff_cslib.mpr (polyReducible_iff_cslib.mp h).compl

/-- **P is closed under polynomial-time reductions.** -/
theorem mem_PClass_of_polyReducible {L L' : Language Bool} (h : PolyReducible L L')
    (hL' : L' ∈ PClass) : L ∈ PClass := by
  rw [CslibBridge.PClass_eq_cslibP] at hL' ⊢
  exact (polyReducible_iff_cslib.mp h).mem_P hL'

/-- **NP is closed under polynomial-time reductions.** -/
theorem mem_NPClass_of_polyReducible {L L' : Language Bool} (h : PolyReducible L L')
    (hL' : L' ∈ NPClass) : L ∈ NPClass := by
  rw [NPBridge.NPClass_eq_cslibNP] at hL' ⊢
  exact (polyReducible_iff_cslib.mp h).mem_NP hL'

-- `Language` is a set of words, but it has no `EmptyCollection` instance of its own.
local notation "∅" => (∅ : Set (List Bool))

/-- Even the empty word would have to map to a member of the empty language. -/
theorem not_polyReducible_univ_empty : ¬ PolyReducible (Set.univ : Language Bool) ∅ := by
  rintro ⟨f, -, hf⟩
  exact Set.notMem_empty (f []) ((hf []).mp (Set.mem_univ []))

end PNP.Reductions
