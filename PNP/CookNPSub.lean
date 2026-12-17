/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CookToCslib
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness

/-!
# Cook's NP sits inside cslib-frontier's NP (bridge step S8)

Every language in Cook's NP over a finite alphabet `S` (`Cook.NP S`, `Cook.lean`) is in
cslib-frontier's class NP over `S`, with words encoded letter by letter
(`encList (encFinite S)`, as in S1). This is `NP_subset_cslibNP`, proved here in full.

Take `L ∈ Cook.NP S` with certificate alphabet `S₁`, checking relation `R` and exponent `k`:
`w ∈ L` exactly when some `y` with `|y| ≤ |w|^k` has `R w y`, and Cook's `L_R` is in his P over
`Option (S ⊕ S₁)`. The proof:

* S1 (`P_subset_cslibP`, `CookToCslib.lean`) puts `L_R` in cslib's P over `Option (S ⊕ S₁)`:
  a polynomial-time Boolean decider `g`.
* The check on a pair `(w, y)` is "`|y| ≤ |w|^k`, and `g` accepts `w#y`". Building `w#y` is a
  letter map, a cons and an append, all polynomial-time (`joinWord_poly`). The word `w#y` gives
  back `w` and `y`, because `#` occurs in neither part (`joinWord_injective`), so `g` accepts
  `w#y` exactly when `R w y`. The length test is what keeps over-long certificates out.
* cslib-frontier's `mem_NP_of_check` turns the check into a verifier. It needs a total decoder
  that reads a certificate `y : List S₁` back from any bit string: each letter is read from its
  unary code, a code that is too long being read as the last letter (`finiteDecoder`). Over an
  empty `S₁` the only certificate is `[]` (`certDecoder`).
* Certificate size: the code of `y` has at most `(2|S₁| + 1)|y|` bits, and
  `|y| ≤ |w|^k ≤ (code length of w)^k`, so the polynomial `(2|S₁| + 1) X^k` bounds it.

The empty alphabet `S` needs no special case. This is only one direction (Cook's NP inside
cslib's NP); the other direction is step S9, proved in `CookNPSup.lean`, not here.
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Encoding Cslib.Turing ComputableInPolyTime

/-! ### Decoding certificates -/

/-- Unary codes of `Fin n`. -/
private def encFinUnary (n : ℕ) : Fin n ↪ List Bool :=
  ⟨fun i => encUnary i.val, fun _ _ h => Fin.val_injective (encUnary.injective h)⟩

/-- The size of a finite type, as `encFinite` counts it. -/
private noncomputable abbrev size (α : Type) [Finite α] : ℕ :=
  @Fintype.card α (Fintype.ofFinite α)

/-- The enumeration of a finite type that `encFinite` uses. -/
private noncomputable abbrev rank (α : Type) [Finite α] : α ≃ Fin (size α) :=
  @Fintype.equivFin α (Fintype.ofFinite α)

private theorem encFinite_eq (α : Type) [Finite α] (a : α) :
    encFinite α a = encUnary (rank α a).val := rfl

private theorem size_pos (α : Type) [Finite α] [Nonempty α] : 0 < size α :=
  @Fintype.card_pos α (Fintype.ofFinite α) _

/-- Capping a number at the last rank gives a rank. -/
private theorem min_lt_size (α : Type) [Finite α] [Nonempty α] (m : ℕ) :
    min m (size α - 1) < size α := by
  have := size_pos α
  omega

/-- A word decodes to the letter whose rank is the word's length, capped at the last rank. -/
private noncomputable def finiteDecoder (α : Type) [Finite α] [Nonempty α] :
    Decoder (encFinite α) where
  decode w := (rank α).symm ⟨min w.length (size α - 1), min_lt_size α _⟩
  decode_enc a := by
    have h : (⟨min (encFinite α a).length (size α - 1), min_lt_size α _⟩ : Fin (size α)) =
        rank α a :=
      Fin.ext (show min (encFinite α a).length (size α - 1) = (rank α a).val by
        rw [encFinite_eq, encUnary_apply, List.length_replicate]
        have := (rank α a).isLt
        omega)
    exact (congrArg (rank α).symm h).trans ((rank α).symm_apply_apply a)
  computable := by
    have hmin : ComputableInPolyTime
        (fun m : ℕ => (⟨min m (size α - 1), min_lt_size α m⟩ : Fin (size α)))
        encUnary (encFinUnary _) :=
      (unary_min.comp (id'.prod (const _))).of_enc_eq fun _ => rfl
    exact ((of_finite (encIn := encFinUnary _) (encOut := encFinite α) (rank α).symm).comp
      (hmin.comp Decoder.unary.computableInPolyTime)).exists_degree

open Classical in
/-- Certificates `y : List S₁` are decoded letter by letter; over an empty `S₁` the only
certificate is `[]`. -/
private noncomputable def certDecoder (S₁ : Type) [Finite S₁] :
    Decoder (encList (encFinite S₁)) :=
  if h : Nonempty S₁ then (@finiteDecoder S₁ _ h).list else
    { decode := fun _ => []
      decode_enc := fun l => by
        cases l with
        | nil => rfl
        | cons a _ => exact absurd ⟨a⟩ h
      computable := ⟨_, _, ComputableInDegree.const []⟩ }

/-! ### The word `w#y` -/

/-- Cook's word `w#y` over `Option (S ⊕ S₁)`, with `none` for `#`. -/
private def joinWord {S S₁ : Type} (x : List S × List S₁) : List (Option (S ⊕ S₁)) :=
  x.1.map (some ∘ Sum.inl) ++ none :: x.2.map (some ∘ Sum.inr)

/-- `w#y` gives back `w` and `y`: `#` occurs in neither part. -/
private theorem joinWord_injective {S S₁ : Type} :
    Function.Injective (joinWord (S := S) (S₁ := S₁)) := by
  intro x x' h
  unfold joinWord at h
  rw [List.append_cons_inj_of_notMem (by simp) (by simp)] at h
  obtain ⟨h₁, -, h₂⟩ := h
  exact Prod.ext ((List.map_inj_right (by simp)).1 h₁) ((List.map_inj_right (by simp)).1 h₂)

private theorem joinWord_mem_checkLang {S S₁ : Type} {R : List S → List S₁ → Prop}
    (w : List S) (y : List S₁) : joinWord (w, y) ∈ checkLang R ↔ R w y := by
  constructor
  · rintro ⟨w', y', hR, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (joinWord_injective (a₁ := (w, y)) (a₂ := (w', y')) h)
    exact hR
  · exact fun hR => ⟨w, y, hR, rfl⟩

/-- Building `w#y` is polynomial-time: a letter map on each part, a cons and an append. -/
private theorem joinWord_poly {S S₁ : Type} [Finite S] [Finite S₁] :
    ComputableInPolyTime (joinWord (S := S) (S₁ := S₁))
      (encProd (encList (encFinite S)) (encList (encFinite S₁)))
      (encList (encFinite (Option (S ⊕ S₁)))) :=
  listAppend' ((map (of_finite _)).comp (fst _ _))
    (cons' (const none) ((map (of_finite _)).comp (snd _ _)))

/-- **Bridge step S8.** Cook's NP over a finite alphabet is inside cslib-frontier's NP. -/
theorem NP_subset_cslibNP (S : Type) [Finite S] (L : Language S) (hL : L ∈ NP S) :
    (L : Set (List S)) ∈ Cslib.Complexity.NP (encList (encFinite S)) := by
  obtain ⟨S₁, _, R, k, hR, hLR⟩ := hL
  obtain ⟨g, hg, hgR⟩ := P_subset_cslibP _ _ hR
  let check : List S × List S₁ → Bool := fun x =>
    decide (x.2.length ≤ x.1.length ^ k) && g (joinWord x)
  have hcheck : ComputableInPolyTime check
      (encProd (encList (encFinite S)) (encList (encFinite S₁))) encBool :=
    bool_and' (unary_le' ((length_list _).comp (snd _ _))
        ((unary_pow k).comp ((length_list _).comp (fst _ _))))
      (hg.comp joinWord_poly)
  have hcheck_iff (w : List S) (y : List S₁) :
      check (w, y) = true ↔ y.length ≤ w.length ^ k ∧ R w y := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← hgR]
    exact and_congr_right fun _ => joinWord_mem_checkLang w y
  refine Cslib.Complexity.mem_NP_of_check
    (p := Polynomial.C (2 * Nat.card S₁ + 1) * Polynomial.X ^ k)
    (certDecoder S₁) hcheck (fun w y h => (hLR w).2 ⟨y, (hcheck_iff w y).1 h⟩) fun w hw => ?_
  obtain ⟨y, hy, hRy⟩ := (hLR w).1 hw
  refine ⟨y, (hcheck_iff w y).2 ⟨hy, hRy⟩, ?_⟩
  have h₁ := length_encList_le (encFinite S₁) y (b := Nat.card S₁)
    fun a _ => (length_encFinite_lt a).le
  have h₂ : w.length ^ k ≤ (encList (encFinite S) w).length ^ k :=
    Nat.pow_le_pow_left (length_le_length_encList _ w) k
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  calc (encList (encFinite S₁) y).length ≤ y.length * (2 * Nat.card S₁ + 1) := h₁
    _ ≤ (encList (encFinite S) w).length ^ k * (2 * Nat.card S₁ + 1) :=
      Nat.mul_le_mul_right _ (hy.trans h₂)
    _ = (2 * Nat.card S₁ + 1) * (encList (encFinite S) w).length ^ k := Nat.mul_comm _ _

end PNP.Cook
