/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Cook
public import Mathlib.Tactic.DeriveFintype

/-!
# Cook's definitions are not vacuous, and two broken copies are told apart

`Cook.lean` writes down Cook's one-tape machines, his P and his NP. Here, over any finite input
alphabet `S`:

* the empty and the full language are in Cook's P (machines that halt at once);
* "length at least 2" is in Cook's P (a four-state machine, two steps);
* the empty language is in Cook's NP (`empty_mem_NP`, an always-false checking relation), so
  NP and `checkLang` are not vacuous;
* two broken copies of Cook's P are proved different from the real one:
  - `PHalts`: `L(M)` read as "the words on which `M` halts" (not "accepts");
  - `PNoK` (for non-empty `S`): Cook's clock `n^k + k` with the `+ k` dropped. For `k ≥ 1` the
    empty input gets `0^k = 0` steps, so the machine halts at once; for `k = 0` every input gets
    `|w|^0 = 1` step. Either way no language in the broken class tells `[a]` from `[a, a]`;
    "length at least 2" does.

NOT done here: a mutant of NP, `P ⊆ NP` for Cook's classes, and anything about P vs NP.
-/

@[expose] public section

namespace PNP.Cook.Sanity

open PNP.Cook PNP.Cook.TM

variable (S : Type) [Finite S]

/-! ## Machines that halt at once -/

/-- Starts in state `b` (`true` = accept, `false` = reject) and so halts at once. -/
noncomputable def constTM (b : Bool) : TM S where
  Γ := Option S
  instFintypeΓ := Fintype.ofFinite _
  instDecEqΓ := Classical.decEq _
  blank := none
  input := ⟨some, Option.some_injective S⟩
  input_ne_blank _ := Option.some_ne_none _
  Q := Bool
  q₀ := b
  accept := true
  reject := false
  accept_ne_reject := by decide
  δ q a := (q, a, .right)

theorem constTM_halted (b : Bool) (w : List S) :
    (constTM S b).Halted ((constTM S b).run w 0) := by
  cases b
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem constTM_polyTime (b : Bool) : (constTM S b).RunsInPolyTime :=
  ⟨0, fun w => ⟨0, Nat.zero_le _, constTM_halted S b w⟩⟩

theorem empty_mem_P : (∅ : Set (List S)) ∈ P S :=
  ⟨constTM S false, constTM_polyTime S false,
    Set.eq_empty_of_forall_notMem fun w (h : w ∈ (constTM S false).lang) => by
    rw [mem_lang_iff_of_halted (constTM_halted S false w)] at h; exact Bool.false_ne_true h⟩

theorem univ_mem_P : (Set.univ : Set (List S)) ∈ P S :=
  ⟨constTM S true, constTM_polyTime S true,
    Set.eq_univ_of_forall fun w => show w ∈ (constTM S true).lang by
    rw [mem_lang_iff_of_halted (constTM_halted S true w)]; rfl⟩

/-! ## "Length at least 2" -/

/-- States of the length-at-least-2 machine. -/
inductive G2 | start | one | yes | no
  deriving DecidableEq, Fintype

/-- Read one letter, then a second; a blank at either point rejects. -/
noncomputable def atLeastTwoTM : TM S where
  Γ := Option S
  instFintypeΓ := Fintype.ofFinite _
  instDecEqΓ := Classical.decEq _
  blank := none
  input := ⟨some, Option.some_injective S⟩
  input_ne_blank _ := Option.some_ne_none _
  Q := G2
  q₀ := .start
  accept := .yes
  reject := .no
  accept_ne_reject := by decide
  δ q a := match q, a with
    | .start, some _ => (.one, a, .right)
    | .one, some _ => (.yes, a, .right)
    | _, _ => (.no, a, .right)

/-- The language of words of length at least 2. -/
def atLeastTwo : Language S := {w | 2 ≤ w.length}

theorem atLeastTwoTM_run (w : List S) :
    ((atLeastTwoTM S).run w 2).q = if 2 ≤ w.length then .yes else .no := by
  rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;>
    simp [run_succ, step, init, initTape, Halted, atLeastTwoTM, moveBy, Function.update]

theorem atLeastTwoTM_halted (w : List S) :
    (atLeastTwoTM S).Halted ((atLeastTwoTM S).run w 2) := by
  unfold Halted; rw [atLeastTwoTM_run]
  by_cases h : 2 ≤ w.length <;> simp [h, atLeastTwoTM]

theorem atLeastTwo_mem_P : atLeastTwo S ∈ P S :=
  ⟨atLeastTwoTM S, ⟨2, fun w => ⟨2, Nat.le_add_left _ _, atLeastTwoTM_halted S w⟩⟩, by
    refine Set.ext fun w => ?_
    change w ∈ (atLeastTwoTM S).lang ↔ 2 ≤ w.length
    rw [mem_lang_iff_of_halted (atLeastTwoTM_halted S w), atLeastTwoTM_run]
    by_cases h : 2 ≤ w.length <;> simp [h, atLeastTwoTM]⟩

/-! ## Cook's NP is not vacuous -/

/-- An always-false checking relation has the empty `L_R`, which is in P; so `∅ ∈ NP`. -/
theorem empty_mem_NP : (∅ : Set (List S)) ∈ NP S := by
  refine ⟨Unit, inferInstance, fun _ _ => False, 0, ?_, fun w => ?_⟩
  · have hR : checkLang (fun (_ : List S) (_ : List Unit) => False) =
        (∅ : Set (List (Option (S ⊕ Unit)))) :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h, _⟩ => h
    have := Fintype.ofFinite S
    rw [hR]; exact empty_mem_P _
  · exact ⟨fun h => (Set.notMem_empty w h).elim, fun ⟨_, _, h⟩ => h.elim⟩

/-! ## Mutant 1: "halts" instead of "accepts" -/

namespace Mutant

/-- Broken P: the language of `M` is the set of words on which it halts. -/
def PHalts (S : Type) : Set (Language S) :=
  {L | ∃ M : TM S, M.RunsInPolyTime ∧ {w | ∃ t, M.Halted (M.run w t)} = L}

omit [Finite S] in
theorem empty_notMem_PHalts : (∅ : Set (List S)) ∉ PHalts S := by
  rintro ⟨M, ⟨k, hk⟩, hL⟩
  obtain ⟨t, -, ht⟩ := hk []
  have : ([] : List S) ∈ ({w | ∃ t, M.Halted (M.run w t)} : Set (List S)) := ⟨t, ht⟩
  rw [hL] at this; exact this

theorem P_ne_PHalts : P S ≠ PHalts S := fun h =>
  empty_notMem_PHalts S (h ▸ empty_mem_P S)

/-! ## Mutant 2: the clock `n^k` without `+ k` -/

/-- Broken clock: every input of length `n` halts within `n^k` steps. -/
def RunsInPolyTimeNoK {S : Type} (M : TM S) : Prop :=
  ∃ k : ℕ, ∀ w : List S, M.HaltsWithin w (w.length ^ k)

/-- Broken P with that clock. -/
def PNoK (S : Type) : Set (Language S) := {L | ∃ M : TM S, RunsInPolyTimeNoK M ∧ M.lang = L}

/-- The state after one step depends only on the first letter. -/
theorem q_run_one {S : Type} (M : TM S) (a : S) (w w' : List S) :
    (M.run (a :: w) 1).q = (M.run (a :: w') 1).q := by
  rw [run_succ, run_succ, run_zero, run_zero]
  by_cases h : M.Halted (M.init (a :: w))
  · have h' : M.Halted (M.init (a :: w')) := h
    rw [step_of_halted h, step_of_halted h']; rfl
  · have h' : ¬ M.Halted (M.init (a :: w')) := h
    rw [step_of_not_halted h, step_of_not_halted h']
    simp [init, initTape]

/-- Every language in the broken class treats `[a]` and `[a, a]` alike. -/
theorem PNoK_firstLetter {S : Type} {L : Language S} (hL : L ∈ PNoK S) (a : S) :
    [a] ∈ L ↔ [a, a] ∈ L := by
  obtain ⟨M, ⟨k, hk⟩, rfl⟩ := hL
  rcases k with _ | k
  · obtain ⟨t₁, h₁, H₁⟩ := hk [a]
    obtain ⟨t₂, h₂, H₂⟩ := hk [a, a]
    simp only [pow_zero] at h₁ h₂
    have G₁ := halted_mono H₁ h₁
    have G₂ := halted_mono H₂ h₂
    rw [mem_lang_iff_of_halted G₁, mem_lang_iff_of_halted G₂, q_run_one M a [] [a]]
  · obtain ⟨t, ht, H⟩ := hk []
    obtain rfl : t = 0 := by simpa using ht
    have G : ∀ v : List S, M.Halted (M.run v 0) := fun _ => H
    rw [mem_lang_iff_of_halted (G _), mem_lang_iff_of_halted (G _)]; rfl

omit [Finite S] in
theorem atLeastTwo_notMem_PNoK [Nonempty S] : atLeastTwo S ∉ PNoK S := fun h => by
  obtain ⟨a⟩ := ‹Nonempty S›
  have := (PNoK_firstLetter h a).mpr (show 2 ≤ 2 from le_rfl)
  exact absurd (show 2 ≤ 1 from this) (by decide)

/-- Dropping `+ k` from Cook's clock changes P (over any non-empty finite alphabet). -/
theorem P_ne_PNoK [Nonempty S] : P S ≠ PNoK S := fun h =>
  atLeastTwo_notMem_PNoK S (h ▸ atLeastTwo_mem_P S)

end Mutant

end PNP.Cook.Sanity
