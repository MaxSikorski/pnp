/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookP
public import CslibFrontier.Computability.Complexity.Classes.NP.StrictVerifier

/-!
# cslib-frontier's NP sits inside Cook's NP (bridge step S9)

`cslibNP_subset_NP`: every language in cslib-frontier's NP over a finite alphabet `S` (words
encoded letter by letter, `encList (encFinite S)`) is in Cook's NP over `S`.

cslib's NP gives a polynomial `p` and a polynomial-time verifier `V`: `w` is in the language
exactly when `V` accepts `w` with some certificate of exactly `p(|enc w|)` bits. Cook's
certificate alphabet is `Σ₁ = Bool`, and his checking relation is `check`:

* A word of length at most 1 takes the empty certificate, and whether it is in the language is
  read from a fixed table on its letter (`shortTable`). Cook's bound `|y| ≤ |w|^k` has no `+ k`,
  so at these lengths it allows at most one certificate letter, too few for `V` in general.
* A longer word runs `V` behind cslib's certificate-length check (`strictVerifier`). For
  `|w| ≥ 2` the length `p(|enc w|)` fits under `|w|^k` for one fixed `k`
  (`exists_certificate_bound`).

Cook's `L_R = {w#y}` is decided in cslib's P over `Option (S ⊕ Bool)` (`decider`): collect the
`Σ` letters and the bits of the word, check that the word is exactly `w#y` for them, and run
`check` on the two parts. Each piece is a rule of cslib's polynomial-time calculus (`flatMap`,
`map`, `++`, equality, `strictVerifier`, a table on a finite type). S7 (`mem_P_iff_cslib`) then
puts `L_R` in Cook's P.

Proved (2026-12-08), with no gaps and only the standard three axioms. S7's half "cslib's P
inside Cook's P" comes from S5 and S6, proved in their own files, not from this file. The other
inclusion, Cook's NP inside cslib's NP, is S8 (`CookNPSub.lean`).
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Encoding Cslib.Turing

section S9

variable {S : Type}

/-- The input letter carried by a letter of `Σ ∪ Σ₁ ∪ {#}`, as a list of length at most one. -/
private def leftPart : Option (S ⊕ Bool) → List S
  | some (Sum.inl a) => [a]
  | _ => []

/-- The certificate bit carried by a letter of `Σ ∪ Σ₁ ∪ {#}`, as a list of length at most one. -/
private def rightPart : Option (S ⊕ Bool) → List Bool
  | some (Sum.inr b) => [b]
  | _ => []

/-- Cook's word `w#y`. -/
private def glue (w : List S) (y : List Bool) : List (Option (S ⊕ Bool)) :=
  w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)

private theorem flatMap_leftPart_glue (w : List S) (y : List Bool) :
    (glue w y).flatMap leftPart = w := by
  have hy : (y.map (some ∘ Sum.inr)).flatMap (leftPart (S := S)) = [] := by
    induction y <;> simp_all [leftPart]
  induction w with
  | nil => simpa [glue, leftPart] using hy
  | cons a w ih => simpa [glue, leftPart] using ih

private theorem flatMap_rightPart_glue (w : List S) (y : List Bool) :
    (glue w y).flatMap rightPart = y := by
  have hw : (w.map (some ∘ Sum.inl)).flatMap (rightPart (S := S)) = [] := by
    induction w <;> simp_all [rightPart]
  have hy : (y.map (some ∘ Sum.inr)).flatMap (rightPart (S := S)) = y := by
    induction y <;> simp_all [rightPart]
  simp [glue, List.flatMap_append, hw, hy, rightPart]

/-- Decide Cook's `L_R` from a Boolean check: split the word into its `Σ` letters and its bits,
check that it is exactly `w#y` for those, and run the check on the parts. -/
private def decider [DecidableEq S] (check : List S × List Bool → Bool)
    (u : List (Option (S ⊕ Bool))) : Bool :=
  decide (u = glue (u.flatMap leftPart) (u.flatMap rightPart)) &&
    check (u.flatMap leftPart, u.flatMap rightPart)

private theorem decider_eq_true_iff [DecidableEq S] (check : List S × List Bool → Bool)
    (u : List (Option (S ⊕ Bool))) :
    decider check u = true ↔ ∃ w y, check (w, y) = true ∧ u = glue w y := by
  constructor
  · intro h
    simp only [decider, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨_, _, h.2, h.1⟩
  · rintro ⟨w, y, hc, rfl⟩
    simp only [decider, flatMap_leftPart_glue, flatMap_rightPart_glue, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨trivial, hc⟩

open ComputableInPolyTime in
/-- The decider is polynomial-time when the check is, with words encoded letter by letter. Each
letter function is a table on the finite letter type (`of_finite`); the certificate bits are
read off as a framed list and turned into the raw bit string the verifier expects. -/
private theorem decider_poly [Finite S] [DecidableEq S] {check : List S × List Bool → Bool}
    (hcheck : ComputableInPolyTime check
      (encProd (encList (encFinite S)) MultiTapeTM.encBits) encBool) :
    ComputableInPolyTime (decider check) (encList (encFinite (Option (S ⊕ Bool)))) encBool := by
  have hW : ComputableInPolyTime (fun u : List (Option (S ⊕ Bool)) => u.flatMap leftPart)
      (encList (encFinite (Option (S ⊕ Bool)))) (encList (encFinite S)) :=
    flatMapWithInput id' ((of_finite leftPart).comp (snd _ _))
  have hY : ComputableInPolyTime (fun u : List (Option (S ⊕ Bool)) => u.flatMap rightPart)
      (encList (encFinite (Option (S ⊕ Bool)))) (encList encBool) :=
    flatMapWithInput id' ((of_finite rightPart).comp (snd _ _))
  have hglue : ComputableInPolyTime
      (fun u : List (Option (S ⊕ Bool)) => glue (u.flatMap leftPart) (u.flatMap rightPart))
      (encList (encFinite (Option (S ⊕ Bool)))) (encList (encFinite (Option (S ⊕ Bool)))) :=
    listAppend' ((map (of_finite _)).comp hW) (cons' (const none) ((map (of_finite _)).comp hY))
  exact bool_and' (decide_eq' id' hglue)
    (hcheck.comp (hW.prod ((bits_encList_polyTime encBool).2.comp hY)))

/-- Membership in `L` for words of length at most one, as a finite table on the first letter. -/
private noncomputable def shortTable (L : Language S) (o : Option S) : Bool :=
  @decide (o.toList ∈ L) (Classical.propDecidable _)

/-- Cook's checking relation, as a Boolean function: a word of length at most one takes the
empty certificate and is looked up in a table; a longer word runs the length-checked verifier. -/
private noncomputable def check [Finite S] (L : Language S) (p : Polynomial ℕ)
    (V : List S × List Bool → Bool) (x : List S × List Bool) : Bool :=
  if x.1.tail.isEmpty then x.2.isEmpty && shortTable L x.1.head?
  else Cslib.Complexity.strictVerifier (encList (encFinite S)) p V x

open ComputableInPolyTime in
/-- The check is polynomial-time: a test on the tail, a table on the first letter, or the
length-checked verifier. -/
private theorem check_poly [Finite S] (L : Language S) (p : Polynomial ℕ)
    {V : List S × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd (encList (encFinite S)) MultiTapeTM.encBits) encBool) :
    ComputableInPolyTime (check L p V)
      (encProd (encList (encFinite S)) MultiTapeTM.encBits) encBool := by
  have h1 := fst (encList (encFinite S)) MultiTapeTM.encBits
  have h2 := snd (encList (encFinite S)) MultiTapeTM.encBits
  exact ComputableInPolyTime.ite ((listIsEmpty' _).comp ((listTail _).comp h1))
    (bool_and' (bitsIsEmpty.comp h2)
      ((of_finite (shortTable L)).comp ((head? (encFinite S)).comp h1)))
    (Cslib.Complexity.computableInPolyTime_strictVerifier _ p hV)

/-- Cook's bound `|w|^k` (no `+ k`) covers the certificate length once `|w| ≥ 2`. -/
private theorem exists_certificate_bound [Finite S] (p : Polynomial ℕ) :
    ∃ k : ℕ, ∀ w : List S, 2 ≤ w.length →
      p.eval (encList (encFinite S) w).length ≤ w.length ^ k := by
  obtain ⟨c', d, hle⟩ := Cslib.polynomiallyBounded_iff_le.mp
    (Cslib.PolynomiallyBounded.polynomial_eval
      (p.comp (Polynomial.C (2 * Nat.card S + 1) * Polynomial.X)))
  obtain ⟨K, hK⟩ := exists_pow_add c' d
  refine ⟨K + 1, fun w hw => ?_⟩
  have henc : (encList (encFinite S) w).length ≤ (2 * Nat.card S + 1) * w.length := by
    rw [mul_comm]
    exact length_encList_le (encFinite S) w fun a _ => (length_encFinite_lt a).le
  have h1 : p.eval (encList (encFinite S) w).length ≤
      (p.comp (Polynomial.C (2 * Nat.card S + 1) * Polynomial.X)).eval w.length := by
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Polynomial.eval_mono p henc
  have h2 := hle w.length
  have h3 := hK w.length
  have hlt : K < w.length ^ K := Nat.lt_pow_self (by omega)
  have h4 : 2 * w.length ^ K ≤ w.length * w.length ^ K := Nat.mul_le_mul_right _ hw
  rw [pow_succ]
  nlinarith

end S9

/-- **Bridge step S9.** cslib-frontier's NP over a finite alphabet is inside Cook's NP. -/
theorem cslibNP_subset_NP (S : Type) [Finite S] (L : Language S)
    (hL : (L : Set (List S)) ∈ Cslib.Complexity.NP (encList (encFinite S))) : L ∈ NP S := by
  classical
  obtain ⟨p, V, hV, hver⟩ := hL
  obtain ⟨k, hk⟩ := exists_certificate_bound (S := S) p
  refine ⟨Bool, inferInstance, fun w y => check L p V (w, y) = true, k, ?_, fun w => ?_⟩
  · rw [mem_P_iff_cslib]
    exact ⟨decider (check L p V), decider_poly (check_poly L p hV),
      fun u => (decider_eq_true_iff _ u).symm⟩
  · by_cases hw : w.tail.isEmpty
    · have hw' : w.head?.toList = w := by
        rcases w with _ | ⟨a, t⟩
        · rfl
        · simp only [List.tail_cons, List.isEmpty_iff] at hw
          simp [hw]
      simp only [check, hw, ite_true, Bool.and_eq_true, List.isEmpty_iff, shortTable, hw',
        decide_eq_true_eq]
      constructor
      · intro h
        exact ⟨[], by simp, rfl, h⟩
      · rintro ⟨y, -, -, h⟩
        exact h
    · have h2 : 2 ≤ w.length := by
        rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at hw
        · simp at hw
        · simp
      simp only [check, hw, Bool.false_eq_true, ite_false,
        Cslib.Complexity.strictVerifier_eq_true_iff]
      refine (hver w).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy, hacc⟩
        exact ⟨y, hy ▸ hk w h2, hy, hacc⟩
      · rintro ⟨y, -, hy, hacc⟩
        exact ⟨y, hy, hacc⟩

end PNP.Cook
