/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookP

/-!
# Cook's NP exactly as he wrote it (bridge step S7b)

`Cook.NP` (`Cook.lean`) writes `L_R` over the disjoint alphabet `Option (S ⊕ S₁)`, so certificate
letters never coincide with input letters or with `#`. Cook's text only asks `# ∉ Σ`: `Σ₁` may
share letters with `Σ` and may contain `#`. `NPBroad` is his definition as written: one alphabet
`A` covered by `Σ` (through `ι`), `Σ₁` (through `ι₁`) and `#` (`sep`), with `# ∉ Σ`.
`NP_eq_NPBroad`: the two classes agree, so the restriction in `Cook.NP` costs nothing.

How the proof goes:

* `Cook.NP ⊆ NPBroad` is a renaming: take `A = Option (S ⊕ S₁)` with `#` as `none`; then
  `checkLangIn` is `checkLang`. No complexity argument is needed.
* `NPBroad ⊆ Cook.NP` keeps the same `S₁`, `R` and `k`. The alphabet `A` is finite, since the
  finite `Σ`, `Σ₁` and `#` cover it. A word `u` over the disjoint letters is in `checkLang R`
  exactly when its image under the letter map (`#` to `sep`, `Σ` through `ι`, `Σ₁` through `ι₁`)
  is in `checkLangIn ι ι₁ sep R` and `u` has the shape `w#y` (`mem_checkLang_iff`). The image
  splits at its first `sep` in only one way, because `sep` is not a letter of `Σ`
  (`split_unique`). Both tests are polynomial time in cslib-frontier's calculus: the letter map
  is a function on a finite type mapped over the word, the shape test is a three-state scan, and
  the two answers are joined by a Boolean "and". S7 (`mem_P_iff_cslib`) moves `checkLangIn` from
  Cook's P over `A` into cslib's P, and brings `checkLang R` back into Cook's P over
  `Option (S ⊕ S₁)`.

Proved (2026-12-08): `NP_eq_NPBroad`, with no gaps and only Lean's three standard axioms
(choice, propositional extensionality, quotients). The way back from cslib's P to Cook's P (the
second use of S7) comes from steps S5 (`exists_singleTape_of_mem_cslibP`) and S6
(`mem_P_of_decidesByHeadInTime`), proved in their own files. No Cook machine is built by hand.
`NPBroad` still differs from Cook's text in two harmless ways, listed at `NPBroad`; NOT proved
here: that an empty `Σ₁` adds nothing.
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

/-- Cook's `L_R = {w#y | R(w, y)}` with one alphabet `A` for the whole word: `Σ` sits in `A`
through `ι`, `Σ₁` through `ι₁`, and `sep` is `#`. -/
def checkLangIn {S S₁ A : Type} (ι : S → A) (ι₁ : S₁ → A) (sep : A)
    (R : List S → List S₁ → Prop) : Language A :=
  {u | ∃ w y, R w y ∧ u = w.map ι ++ sep :: y.map ι₁}

/-- Cook's NP exactly as written: the word `w#y` is over `Σ ∪ Σ₁ ∪ {#}` (`A`, covered by the
three parts), `# ∉ Σ`, and `Σ₁` may share letters with `Σ` or contain `#`. It keeps the length
bound of `Cook.NP` and of Cook's text, `|y| ≤ |w|^k` inside the existential, which gives the same
class as asking `R` itself to be polynomially balanced (a standard fact, not proved here); only
the disjoint-alphabet assumption of `Cook.NP` is relaxed. Two harmless differences from Cook's
text remain:
* `Σ₁` may be empty (Cook's `Σ₁` is a finite alphabet, so non-empty). A witness with an empty
  `Σ₁` becomes one with `Σ₁ = Unit` mapped to `#`, with the same `A` and the same `L_R` (not
  proved in this library).
* `P` is `Cook.P`, with the modelling choices listed in `Cook.lean`. -/
def NPBroad (S : Type) : Set (Language S) :=
  {L | ∃ (S₁ A : Type) (_ : Finite S₁) (ι : S ↪ A) (ι₁ : S₁ ↪ A) (sep : A)
      (R : List S → List S₁ → Prop) (k : ℕ),
    sep ∉ Set.range ι ∧ (∀ a : A, a ∈ Set.range ι ∨ a ∈ Set.range ι₁ ∨ a = sep) ∧
    checkLangIn ι ι₁ sep R ∈ P A ∧
    ∀ w, w ∈ L ↔ ∃ y : List S₁, y.length ≤ w.length ^ k ∧ R w y}

open Turing.MultiTapeTM Cslib.Encoding

/-! ## From one shared alphabet back to disjoint letters -/

section Broad

variable {S S₁ A : Type}

/-- The letter map onto the shared alphabet: `#` (`none`) goes to `sep`, a letter of `Σ` goes
through `ι`, a letter of `Σ₁` through `ι₁`. -/
private def letterMap (ι : S → A) (ι₁ : S₁ → A) (sep : A) : Option (S ⊕ S₁) → A
  | none => sep
  | some (.inl a) => ι a
  | some (.inr b) => ι₁ b

/-- One step of the shape check for "letters of `Σ`, then `#`, then letters of `Σ₁`". The state
`some false` means "still before `#`", `some true` means "after `#`", `none` means "malformed". -/
private def shapeStep : Option Bool → Option (S ⊕ S₁) → Option Bool
  | some false, some (.inl _) => some false
  | some false, none => some true
  | some true, some (.inr _) => some true
  | _, _ => none

/-- The word has the shape `w#y`: letters of `Σ`, one `#`, then letters of `Σ₁`. -/
private def shapeOK (u : List (Option (S ⊕ S₁))) : Bool :=
  decide (u.foldl shapeStep (some false) = some true)

/-- Once malformed, always malformed. -/
private theorem foldl_shapeStep_none (u : List (Option (S ⊕ S₁))) :
    u.foldl shapeStep none = none := by
  induction u with
  | nil => rfl
  | cons x u ih => rcases x with _ | _ | _ <;> exact ih

/-- After `#`, the scan ends well exactly on letters of `Σ₁`. -/
private theorem foldl_shapeStep_true (u : List (Option (S ⊕ S₁))) :
    u.foldl shapeStep (some true) = some true ↔
      ∃ y : List S₁, u = y.map (some ∘ Sum.inr) := by
  induction u with
  | nil => exact ⟨fun _ => ⟨[], rfl⟩, fun _ => rfl⟩
  | cons x u ih =>
    rcases x with _ | a | b
    · simp only [List.foldl_cons, shapeStep, foldl_shapeStep_none, reduceCtorEq, false_iff]
      rintro ⟨_ | ⟨b, y⟩, h⟩ <;> simp at h
    · simp only [List.foldl_cons, shapeStep, foldl_shapeStep_none, reduceCtorEq, false_iff]
      rintro ⟨_ | ⟨b, y⟩, h⟩ <;> simp at h
    · simp only [List.foldl_cons, shapeStep]
      rw [ih]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨b :: y, rfl⟩
      · rintro ⟨_ | ⟨b', y⟩, h⟩
        · simp at h
        · simp only [List.map_cons, Function.comp_apply, List.cons.injEq] at h
          exact ⟨y, h.2⟩

/-- The scan from the start ends well exactly on words of the shape `w#y`. -/
private theorem foldl_shapeStep_false (u : List (Option (S ⊕ S₁))) :
    u.foldl shapeStep (some false) = some true ↔
      ∃ (w : List S) (y : List S₁),
        u = w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rcases x with _ | a | b
    · simp only [List.foldl_cons, shapeStep]
      rw [foldl_shapeStep_true]
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨[], y, rfl⟩
      · rintro ⟨_ | ⟨a', w⟩, y, h⟩
        · simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at h
          exact ⟨y, h⟩
        · simp at h
    · simp only [List.foldl_cons, shapeStep]
      rw [ih]
      constructor
      · rintro ⟨w, y, rfl⟩
        exact ⟨a :: w, y, rfl⟩
      · rintro ⟨_ | ⟨a', w⟩, y, h⟩
        · simp at h
        · simp only [List.map_cons, Function.comp_apply, List.cons_append, List.cons.injEq] at h
          exact ⟨w, y, h.2⟩
    · simp only [List.foldl_cons, shapeStep, foldl_shapeStep_none]
      constructor
      · intro h
        cases h
      · rintro ⟨_ | ⟨a', w⟩, y, h⟩ <;> simp at h

/-- The split at the first `#` is unique, because `#` is not a letter of `Σ`. -/
private theorem split_unique {ι : S → A} (hι : Function.Injective ι) {sep : A}
    (hsep : sep ∉ Set.range ι) {w w' : List S} {Y Y' : List A}
    (h : w.map ι ++ sep :: Y = w'.map ι ++ sep :: Y') : w = w' ∧ Y = Y' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => simpa using h
    | cons b w' =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
        List.cons.injEq] at h
      exact absurd ⟨b, h.1.symm⟩ hsep
  | cons a w ih =>
    cases w' with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append,
        List.cons.injEq] at h
      exact absurd ⟨a, h.1⟩ hsep
    | cons b w' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := ih h.2
      exact ⟨by rw [hι h.1, h1], h2⟩

/-- `L_R` over disjoint letters is the preimage of `L_R` over the shared alphabet, cut down to
words of the shape `w#y`. -/
private theorem mem_checkLang_iff (ι : S ↪ A) (ι₁ : S₁ ↪ A) {sep : A}
    (hsep : sep ∉ Set.range ι) (R : List S → List S₁ → Prop) (u : List (Option (S ⊕ S₁))) :
    u ∈ checkLang R ↔
      u.map (letterMap ι ι₁ sep) ∈ checkLangIn ι ι₁ sep R ∧ shapeOK u = true := by
  have hmap : ∀ (w : List S) (y : List S₁),
      (w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)).map (letterMap ι ι₁ sep) =
        w.map ι ++ sep :: y.map ι₁ := by
    intro w y
    simp only [List.map_append, List.map_cons, List.map_map]
    rfl
  constructor
  · rintro ⟨w, y, hR, rfl⟩
    exact ⟨⟨w, y, hR, hmap w y⟩, decide_eq_true ((foldl_shapeStep_false _).mpr ⟨w, y, rfl⟩)⟩
  · rintro ⟨⟨w, y, hR, h⟩, hok⟩
    obtain ⟨w', y', rfl⟩ := (foldl_shapeStep_false u).mp (of_decide_eq_true hok)
    rw [hmap] at h
    obtain ⟨rfl, hy⟩ := split_unique ι.injective hsep h
    obtain rfl := List.map_injective_iff.mpr ι₁.injective hy
    exact ⟨_, _, hR, rfl⟩

/-- The shape check is a finite-state scan, so it is computable in polynomial time. -/
private theorem shapeOK_poly [Finite S] [Finite S₁] :
    ComputableInPolyTime (shapeOK (S := S) (S₁ := S₁))
      (encList (encFinite (Option (S ⊕ S₁)))) encBool := by
  have hfold := ComputableInPolyTime.foldl_of_bounded_growth
    (encA := encFinite (Option (S ⊕ S₁))) (encL := encList (encFinite (Option (S ⊕ S₁))))
    (encB := encFinite (Option Bool)) (list := id) (init := fun _ => some false)
    (step := shapeStep) ComputableInPolyTime.id' (ComputableInPolyTime.const _)
    (ComputableInPolyTime.of_finite _) (growth := Nat.card (Option Bool))
    (fun s v => by have := length_encFinite_lt (shapeStep s v); omega)
  exact (ComputableInPolyTime.of_finite (fun s : Option Bool => decide (s = some true))).comp hfold

end Broad

/-- **Bridge step S7b.** Over a finite alphabet, `Cook.NP` (disjoint certificate letters) is
Cook's NP as written. -/
theorem NP_eq_NPBroad (S : Type) [Finite S] : NP S = NPBroad S := by
  ext L
  constructor
  · rintro ⟨S₁, hS₁, R, k, hR, hL⟩
    refine ⟨S₁, Option (S ⊕ S₁), hS₁,
      ⟨some ∘ Sum.inl, (Option.some_injective _).comp Sum.inl_injective⟩,
      ⟨some ∘ Sum.inr, (Option.some_injective _).comp Sum.inr_injective⟩, none, R, k,
      fun ⟨_, h⟩ => Option.some_ne_none _ h, ?_, hR, hL⟩
    rintro (_ | s | b)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr (Or.inl ⟨b, rfl⟩)
  · rintro ⟨S₁, A, hS₁, ι, ι₁, sep, R, k, hsep, hcover, hR, hL⟩
    refine ⟨S₁, hS₁, R, k, ?_, hL⟩
    have hsurj : Function.Surjective (letterMap ι ι₁ sep) := by
      intro a
      rcases hcover a with ⟨s, rfl⟩ | ⟨b, rfl⟩ | rfl
      · exact ⟨some (.inl s), rfl⟩
      · exact ⟨some (.inr b), rfl⟩
      · exact ⟨none, rfl⟩
    have : Finite A := Finite.of_surjective _ hsurj
    obtain ⟨f, hf, hfA⟩ := (mem_P_iff_cslib A _).mp hR
    refine (mem_P_iff_cslib _ _).mpr ⟨fun u => f (u.map (letterMap ι ι₁ sep)) && shapeOK u,
      ComputableInPolyTime.bool_and' (hf.comp (ComputableInPolyTime.map
        (ComputableInPolyTime.of_finite _))) shapeOK_poly, fun u => ?_⟩
    rw [Bool.and_eq_true, ← hfA]
    exact mem_checkLang_iff ι ι₁ hsep R u

end PNP.Cook
