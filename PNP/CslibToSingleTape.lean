/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookToCslib
public import PNP.SingleTapeDecider
public import PNP.MapComputes
public import PNP.LetterCode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# cslib-frontier's P gives a one-tape decider that reads Cook's letters (bridge step S5)

A language in cslib-frontier's P over the alphabet `S` (words encoded letter by letter by
`encList (encFinite S)`) is decided by a one-tape machine that reads the letters of `S`
themselves, through an injective letter map, within a polynomial time bound, answering under the
head (`DecidesByHeadInTime`). Route (bridge step S5):

* cslib's P gives a binary multi-tape machine that computes the answer from the code of the word,
  within time and space polynomial in the code's length;
* it is renamed onto the alphabet `S ⊕ Bool` (S3, `computesInTimeAndSpace_map`,
  `MapComputes.lean`) and put in tidy normal form (`tidy`, cslib-frontier);
* it runs after a letter-code machine that writes the binary code of the input
  (S4, `exists_letterCode`, `LetterCode.lean`), also made tidy, through cslib-frontier's
  composition `comp`;
* `toSingleTape` turns the composite into a one-tape decider (S2, `SingleTapeDecider.lean`).

The code of a word is at most `2 |S| + 1` times as long as the word, so every bound polynomial in
the code's length is polynomial in the word's length. The answer `true` sits under the head as
the letter `Sum.inl (Sum.inr true)`; the input letters are read through
`Sum.inl ∘ Sum.inl`, which is injective. Alphabets with zero or one letter need no special case.

Proved here (2026-12-08): `exists_singleTape_of_mem_cslibP`, with no gaps and only the
standard three axioms. Not done here: the one-tape machine is cslib's, not one of Cook's machines;
turning it into one is step S6 (`CookFromSingleTape.lean`).
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Encoding Cslib.Turing

/-- The code of a word is at most `2 |S| + 1` times as long as the word: each letter's code word
has `2 r + 1` bits for a rank `r < |S|`. -/
private theorem length_encList_encFinite_le {S : Type} [Finite S] (x : List S) :
    (encList (encFinite S) x).length ≤ (2 * Nat.card S + 1) * x.length := by
  rw [Cslib.Encoding.length_encList]
  have h : (x.map fun a => (encFinite S a).length).sum ≤ x.length * Nat.card S := by
    have := List.sum_le_length_nsmul (x.map fun a => (encFinite S a).length) (Nat.card S) (by
      simp only [List.mem_map]
      rintro _ ⟨a, -, rfl⟩
      exact (length_encFinite_lt a).le)
    simpa using this
  nlinarith

/-- **Bridge step S5.** cslib-frontier's P over `S` gives a one-tape decider reading `S`'s letters
through an injective letter map, in polynomially bounded time. -/
theorem exists_singleTape_of_mem_cslibP {S : Type} [Finite S] {L : Language S}
    (hL : (L : Set (List S)) ∈ Cslib.Complexity.P (encList (encFinite S))) :
    ∃ (Symbol : Type) (_ : Inhabited Symbol) (_ : Fintype Symbol) (tm : SingleTapeTM Symbol)
      (ι : S → Symbol) (yes : Symbol) (T : ℕ → ℕ),
      Function.Injective ι ∧ Cslib.PolynomiallyBounded T ∧ tm.DecidesByHeadInTime ι L yes T := by
  classical
  -- cslib's P: a binary machine `tm` computes the answer `f x` from the code of `x`, within time
  -- `t` and space `s` of the code's length; bound both by explicit polynomials
  obtain ⟨f, hf, hfL⟩ := hL
  obtain ⟨t, s, ht, hs, k, State, _, tm, htm⟩ := computableInPolyTime_def.mp hf
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  obtain ⟨cs, ds, hcs⟩ := Cslib.polynomiallyBounded_iff_le.mp hs
  -- S4: the letter-code machine `lc`
  obtain ⟨k₀, State₀, _, lc, c, hlc⟩ := exists_letterCode S
  have := Fintype.ofFinite S
  -- the code of a word is at most `B` times as long as the word
  set B := 2 * Nat.card S + 1
  -- S3: `tm` renamed onto `S ⊕ Bool`, with its bounds in terms of the length of `x`
  let eY : Bool ↪ S ⊕ Bool := ⟨Sum.inr, Sum.inr_injective⟩
  have h₁ : ∀ x : List S, (tm.map (Function.Embedding.refl State) eY).ComputesInTimeAndSpace
      ((encList (encFinite S) x).map Sum.inr) [Sum.inr (f x)]
      (ct * (B * x.length + 1) ^ dt) (cs * (B * x.length + 1) ^ ds) := by
    intro x
    have hx := htm x
    have hlen : (encList (encFinite S) x).length + 1 ≤ B * x.length + 1 :=
      Nat.add_le_add_right (length_encList_encFinite_le x) 1
    have ht' : t (encList (encFinite S) x).length ≤ ct * (B * x.length + 1) ^ dt :=
      (hct _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _))
    have hs' : s (encList (encFinite S) x).length ≤ cs * (B * x.length + 1) ^ ds :=
      (hcs _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _))
    exact computesInTimeAndSpace_map _ eY ⟨hx.1, hx.2.1.mono ht', hx.2.2.mono hs'⟩
  -- both machines in tidy normal form, composed: the letter code first, then the decider; the
  -- two marks of `tidy` and the end mark of `comp` are bits
  have hm : (Sum.inr false : S ⊕ Bool) ≠ Sum.inr true := by simp
  let tm₂ := (tidy (Sum.inr false) (Sum.inr true) (tm.map (Function.Embedding.refl State) eY)).comp
    (tidy (Sum.inr false) (Sum.inr true) lc) (Sum.inr false)
  -- the composite's time and space on words of length `n`
  let t₂ : ℕ → ℕ := fun n => (2 * (c * n + c) + 3 * (c * n + c) + 2 * k₀ + 4) +
    (2 * (ct * (B * n + 1) ^ dt) + 3 * (cs * (B * n + 1) ^ ds) + 2 * k + 4) + 4 * (B * n) + 9
  let s₂ : ℕ → ℕ := fun n => (2 * (c * n + c) + 2 * k₀ * (3 * (c * n + c) + 2 * k₀ + 3)) +
    (2 * (cs * (B * n + 1) ^ ds) + 2 * k * (3 * (cs * (B * n + 1) ^ ds) + 2 * k + 3)) +
    5 * (B * n) + (6 * max (k₀ + k₀) (k + k) + 20)
  have h₂ : ∀ x : List S, tm₂.ComputesInTimeAndSpace (x.map Sum.inl) [Sum.inr (f x)]
      (t₂ x.length) (s₂ x.length) := by
    intro x
    have hlen : ((encList (encFinite S) x).map (Sum.inr (α := S))).length ≤ B * x.length := by
      rw [List.length_map]
      exact length_encList_encFinite_le x
    have hc := ((hlc x).computesTidily_tidy hm).comp ((h₁ x).computesTidily_tidy hm)
      (Sum.inr false)
    exact (hc.mono (by simp only [t₂]; omega) (by simp only [s₂]; omega)).computesInTimeAndSpace
  -- S2: one tape; the answer `f x` is the only letter of the output
  have hdec := @decidesByHeadInTime_toSingleTape _ _ _ _ _ (Fintype.ofFinite _) tm₂ Sum.inl L
    (Sum.inr true) t₂ s₂ fun x => ⟨[Sum.inr (f x)], h₂ x, by
      simp only [List.head?_cons, Option.some.injEq, Sum.inr.injEq]
      exact (hfL x).symm⟩
  refine ⟨_, _, _, _, _, _, _, Sum.inl_injective.comp Sum.inl_injective, ?_, hdec⟩
  simp only [t₂]
  fun_prop

end PNP.Cook
