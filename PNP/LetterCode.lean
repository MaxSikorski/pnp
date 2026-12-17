/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step

/-!
# A machine that writes the binary code of each letter (bridge step S4)

cslib-frontier's P over an alphabet `S` hands us binary machines that read the code of a word,
`encList (encFinite S) x`: each letter is written as a fixed word of bits (`delimit` of its rank in
unary, `Encodings/Finite.lean`), and the word as the concatenation of those code words. Cook's
machines read the letters themselves. This file supplies the missing piece: a multi-tape machine
over the alphabet `S ⊕ Bool` that reads `x.map Sum.inl` and writes its code,
`(encList (encFinite S) x).map Sum.inr`, in time and space linear in the length of `x`.

The main statement is more general and simpler to prove: for any finite alphabet `S` and any
map `w` from letters to words, some machine replaces each letter `a` of its input by the word
`w a` (`x.flatMap w`), in linear time and space. This is a finite-state transducer that may write
a whole word per letter. The letter code is the case `w a = delimit (encFinite S a)`
(`exists_letterCode`).

This is bridge step S4; step S5 (`CslibToSingleTape.lean`) runs this machine before the renamed
binary machine of step S3.

## Implementation notes

Let `B` bound the lengths of the words `w a` (there are finitely many letters). The machine
(`flatMapTM`) has no work tapes, and its states are `Unit ⊕ S × Fin (B + 1)`. In the state `inl ()`
it reads the letter `a` under the input head, moves the head right and goes to `inr (a, 0)`; on the
blank after the input it halts. In the state `inr (a, j)` it writes the symbol number `j` of `w a`
and goes to `inr (a, j + 1)`, or, once the whole word is written, goes back to `inl ()`. A letter
costs at most `B + 2` steps and the end of the input one more, so `c = B + 2` works.

Proved here (2026-12-08), complete and checked by Lean: both theorems,
`exists_computesInTimeAndSpace_flatMap` and `exists_letterCode`. Not proved here: the machine is
not tidy (its input head is not rewound at the end), and nothing here combines it with the binary
machine; step S5 does both.
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Encoding

section FlatMap

variable {S Γ : Type}

/-- The states of the machine that writes a word per letter: `inl ()` reads the next letter, and
`inr (a, j)` has written the first `j` symbols of the word of the letter `a`. -/
private abbrev FlatMapState (S : Type) (B : ℕ) : Type := Unit ⊕ S × Fin (B + 1)

/-- The transitions of the machine that writes the word `w a` for each letter `a`, where every
word has at most `B` symbols. -/
private def flatMapTr (w : S → List Γ) (B : ℕ) (hB : ∀ a, (w a).length ≤ B) :
    FlatMapState S B → Option (S ⊕ Γ) → (Fin 0 → Option (S ⊕ Γ)) →
      Action 0 (S ⊕ Γ) (FlatMapState S B)
  | .inl (), some (.inl a), _ => ⟨1, Fin.elim0, none, some (.inr (a, ⟨0, Nat.zero_lt_succ B⟩))⟩
  | .inl (), some (.inr _), _ => ⟨0, Fin.elim0, none, none⟩
  | .inl (), none, _ => ⟨0, Fin.elim0, none, none⟩
  | .inr (a, j), _, _ =>
    if h : j.val < (w a).length then
      ⟨0, Fin.elim0, some (.inr (w a)[j.val]),
        some (.inr (a, ⟨j.val + 1, by have := hB a; omega⟩))⟩
    else ⟨0, Fin.elim0, none, some (.inl ())⟩

/-- The machine that writes the word `w a` for each letter `a` of its input. It has no work
tapes. -/
private def flatMapTM (w : S → List Γ) (B : ℕ) (hB : ∀ a, (w a).length ≤ B) :
    MultiTapeTM 0 (S ⊕ Γ) (FlatMapState S B) :=
  MultiTapeTM.ofTr (.inl ()) (flatMapTr w B hB)

/-- The configuration of `flatMapTM` in the state `st`, with the input head at `pos` and the output
`o` written so far. -/
private def flatMapCfg {B : ℕ} (input : List (S ⊕ Γ)) (st : Option (FlatMapState S B))
    (pos : Fin (input.length + 2)) (o : List (S ⊕ Γ)) : Cfg 0 (S ⊕ Γ) (FlatMapState S B) input :=
  ⟨st, pos, fun _ _ => none, fun _ => 0, o⟩

variable (w : S → List Γ) (B : ℕ) (hB : ∀ a, (w a).length ≤ B)

/-- Reading the letter `a` at input position `i`: the head moves right, and the machine starts
writing `w a`. -/
private lemma flatMapTM_step_read {input : List (S ⊕ Γ)} {i : ℕ} (hi : i < input.length) {a : S}
    (ha : input[i] = .inl a) (pos : Fin (input.length + 2)) (hpos : pos.val = i + 1)
    (o : List (S ⊕ Γ)) :
    (flatMapTM w B hB).step (flatMapCfg input (some (.inl ())) pos o) =
      flatMapCfg input (some (.inr (a, ⟨0, Nat.zero_lt_succ B⟩))) ⟨i + 1 + 1, by omega⟩ o := by
  have hsym : (flatMapCfg (B := B) input (some (.inl ())) pos o).inputSymbol = some (.inl a) := by
    rw [inputSymbolInner i (by simp only [flatMapCfg]; omega) hi, ha]
  rw [step_of_state rfl, hsym]
  tm_step [flatMapCfg, flatMapTM, flatMapTr, hpos]

/-- Writing the symbol number `j` of `w a`. -/
private lemma flatMapTM_step_emit {input : List (S ⊕ Γ)} {a : S} {j : ℕ} (hj : j < (w a).length)
    (pos : Fin (input.length + 2)) (o : List (S ⊕ Γ)) :
    (flatMapTM w B hB).step
        (flatMapCfg input (some (.inr (a, ⟨j, by have := hB a; omega⟩))) pos o) =
      flatMapCfg input (some (.inr (a, ⟨j + 1, by have := hB a; omega⟩))) pos
        (o ++ [.inr (w a)[j]]) := by
  rw [step_of_state rfl]
  tm_step [flatMapCfg, flatMapTM, flatMapTr, hj]

/-- Once the whole word `w a` is written, the machine goes back to reading. -/
private lemma flatMapTM_step_done {input : List (S ⊕ Γ)} (a : S) (pos : Fin (input.length + 2))
    (o : List (S ⊕ Γ)) :
    (flatMapTM w B hB).step
        (flatMapCfg input (some (.inr (a, ⟨(w a).length, by have := hB a; omega⟩))) pos o) =
      flatMapCfg input (some (.inl ())) pos o := by
  rw [step_of_state rfl]
  tm_step [flatMapCfg, flatMapTM, flatMapTr]

/-- On the blank after the input, the machine halts. -/
private lemma flatMapTM_step_end {input : List (S ⊕ Γ)} (pos : Fin (input.length + 2))
    (hpos : pos.val = input.length + 1) (o : List (S ⊕ Γ)) :
    (flatMapTM w B hB).step (flatMapCfg input (some (.inl ())) pos o) =
      flatMapCfg input none pos o := by
  have hsym : (flatMapCfg (B := B) input (some (.inl ())) pos o).inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (.inr hpos)
  rw [step_of_state rfl, hsym]
  tm_step [flatMapCfg, flatMapTM, flatMapTr]

/-- Writing the rest of a word: from the state `inr (a, j)`, the machine writes the symbols of
`w a` from number `j` on and goes back to reading, in `(w a).length - j + 1` steps. -/
private lemma flatMapTM_runFrom_emit {input : List (S ⊕ Γ)} (a : S) (pos : Fin (input.length + 2))
    (j : ℕ) (hj : j ≤ (w a).length) (o : List (S ⊕ Γ)) :
    (flatMapTM w B hB).runFrom
        (flatMapCfg input (some (.inr (a, ⟨j, by have := hB a; omega⟩))) pos o)
        ((w a).length - j + 1) =
      flatMapCfg input (some (.inl ())) pos (o ++ ((w a).drop j).map Sum.inr) := by
  obtain ⟨n, hn⟩ : ∃ n, (w a).length - j = n := ⟨_, rfl⟩
  induction n generalizing j o with
  | zero =>
    obtain rfl : j = (w a).length := by omega
    rw [hn, runFrom_one, flatMapTM_step_done, List.drop_length, List.map_nil, List.append_nil]
  | succ n ih =>
    have hj' : j < (w a).length := by omega
    rw [hn, show n + 1 + 1 = 1 + (n + 1) by omega, runFrom_add, runFrom_one,
      flatMapTM_step_emit w B hB hj', ← show (w a).length - (j + 1) = n by omega,
      ih (j + 1) (by omega) _ (by omega), List.drop_eq_getElem_cons hj', List.map_cons,
      List.append_assoc, List.singleton_append]

/-- From the state `inl ()` at input position `i + 1` of `x.map Sum.inl`, the machine halts
within `(B + 2) * (x.length - i) + 1` steps, having written the words of the letters of
`x.drop i`. -/
private lemma flatMapTM_exists_runFrom_halt (x : List S) (i : ℕ) (hi : i ≤ x.length)
    (pos : Fin ((x.map Sum.inl).length + 2)) (hpos : pos.val = i + 1) (o : List (S ⊕ Γ)) :
    ∃ u ≤ (B + 2) * (x.length - i) + 1, ∃ pos',
      (flatMapTM w B hB).runFrom (flatMapCfg (x.map Sum.inl) (some (.inl ())) pos o) u =
        flatMapCfg (x.map Sum.inl) none pos' (o ++ ((x.drop i).flatMap w).map Sum.inr) := by
  obtain ⟨n, hn⟩ : ∃ n, x.length - i = n := ⟨_, rfl⟩
  induction n generalizing i pos o with
  | zero =>
    obtain rfl : i = x.length := by omega
    refine ⟨1, by omega, pos, ?_⟩
    rw [runFrom_one, flatMapTM_step_end w B hB pos (by simpa using hpos), List.drop_length,
      List.flatMap_nil, List.map_nil, List.append_nil]
  | succ n ih =>
    have hi' : i < x.length := by omega
    have hi'' : i < (x.map (Sum.inl : S → S ⊕ Γ)).length := by simpa using hi'
    obtain ⟨u, hu, pos', hrun⟩ := ih (i + 1) (by omega) ⟨i + 1 + 1, by simp; omega⟩ rfl
      (o ++ (w x[i]).map Sum.inr) (by omega)
    refine ⟨1 + ((w x[i]).length - 0 + 1) + u, ?_, pos', ?_⟩
    · have := hB x[i]
      have h : (B + 2) * (n + 1) = (B + 2) * n + (B + 2) := by ring
      rw [hn, h]
      rw [show x.length - (i + 1) = n by omega] at hu
      omega
    · rw [runFrom_add, runFrom_add, runFrom_one,
        flatMapTM_step_read w B hB hi'' (a := x[i]) (by simp) pos hpos,
        flatMapTM_runFrom_emit w B hB x[i] _ 0 (Nat.zero_le _), List.drop_zero, hrun,
        List.drop_eq_getElem_cons hi', List.flatMap_cons, List.map_append, List.append_assoc]

end FlatMap

/-- **Bridge step S4.** For a finite alphabet `S` and any map `w` from letters to words over `Γ`,
some machine over `S ⊕ Γ` with finitely many states replaces each letter `a` of its input by the
word `w a`: on `x.map Sum.inl` it computes `(x.flatMap w).map Sum.inr` within `c |x| + c` steps
and `c |x| + c` work-tape cells, for a constant `c` that may depend on `S` and `w`. -/
theorem exists_computesInTimeAndSpace_flatMap {S Γ : Type} [Finite S] (w : S → List Γ) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k (S ⊕ Γ) State) (c : ℕ),
      ∀ x : List S, tm.ComputesInTimeAndSpace (x.map Sum.inl) ((x.flatMap w).map Sum.inr)
        (c * x.length + c) (c * x.length + c) := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun a => (w a).length
  refine ⟨0, FlatMapState S B, inferInstance, flatMapTM w B hB, B + 2, fun x => ?_⟩
  obtain ⟨u, hu, pos, hrun⟩ :=
    flatMapTM_exists_runFrom_halt w B hB x 0 (Nat.zero_le _) 1 (by simp) []
  have hinit : (flatMapTM w B hB).initCfg (x.map Sum.inl) =
      flatMapCfg (x.map Sum.inl) (some (.inl ())) 1 [] := rfl
  rw [← hinit, List.drop_zero, List.nil_append] at hrun
  rw [Nat.sub_zero] at hu
  have hhalt :
      ((flatMapTM w B hB).runFrom ((flatMapTM w B hB).initCfg (x.map Sum.inl)) u).Halted := by
    rw [hrun]
    rfl
  refine ⟨⟨u, hhalt, by rw [hrun]; rfl⟩, runsInTime_iff_halted.mpr ?_,
    MultiTapeNTM.runsInSpace_zero_tapes _ _ _⟩
  rw [runFrom_eq_of_halt _ _ (by omega : u ≤ (B + 2) * x.length + (B + 2)) hhalt]
  exact hhalt

/-- **The letter code.** Some machine over `S ⊕ Bool` with finitely many states turns each word
`x.map Sum.inl` into its binary code `(encList (encFinite S) x).map Sum.inr` within `c |x| + c`
steps and `c |x| + c` work-tape cells. The code of a word is the concatenation of the code words
`delimit (encFinite S a)` of its letters, so this is `exists_computesInTimeAndSpace_flatMap`. -/
theorem exists_letterCode (S : Type) [Finite S] :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k (S ⊕ Bool) State) (c : ℕ),
      ∀ x : List S, tm.ComputesInTimeAndSpace (x.map Sum.inl)
        ((encList (encFinite S) x).map Sum.inr) (c * x.length + c) (c * x.length + c) :=
  exists_computesInTimeAndSpace_flatMap fun a => delimit (encFinite S a)

end PNP.Cook
