/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Computability.Encoding
public import Mathlib.Computability.Language

/-!
# P, NP and the P vs NP statement

The definitions follow Stephen Cook's official Clay problem description
("The P versus NP Problem", Clay Mathematics Institute):

* P is the class of languages decided by a deterministic Turing machine in
  polynomial time.
* NP is the class of languages with a polynomial-time *verifier*: `x ∈ L` iff
  some certificate `w` of polynomially bounded length makes the verifier accept
  `(x, w)`. Cook gives exactly this "checking relation" form.

The machine model is Mathlib's `Turing.TM2ComputableInPolyTime` (multi-stack
machines, `Mathlib/Computability/TuringMachine/Computable.lean`). Multi-stack
and single-tape Turing machines simulate each other with polynomial overhead,
so the classes are the same; that equivalence is NOT proved here.

Mathlib's machines take a plain encode function. Two things make an encoding
safe for polynomial time: it must be injective, and it must not inflate
lengths (a unary encoding is injective but exponentially long, and would make
P too big). Every encoding here is a full `Computability.Encoding` (with a
decoder and `decode_encode`), which proves it is injective, and each one is
length-preserving: `x` has length `|x|`, the pair `(x, w)` has length
`|x| + |w| + 1` (`encodePair_length`), and the answer has length 1.

We checked the definitions twice against Cook's text (2026-12-05) and found no
mismatch. The equivalence with Cook's exact model (one-tape machines,
any finite alphabet, `|y| ≤ |x|^k`) is proved in `CookMain.lean` (`Cook.PvsNP_iff`,
2026-12-08). Nothing here is a result about P vs NP; it is only the statement.
-/

@[expose] public section

namespace PNP

open Computability

/-! ## Encodings: inputs are bit strings, verifier inputs are pairs of bit strings -/

/-- Bit strings encode as themselves. -/
def listBoolEnc : Encoding (List Bool) Bool where
  encode := id
  decode := some
  decode_encode _ := rfl

/-- A pair `(x, w)` is written `x`, a separator, then `w`, over the 3-letter
alphabet `Option Bool` (`none` is the separator). -/
def encodePair (p : List Bool × List Bool) : List (Option Bool) :=
  p.1.map some ++ none :: p.2.map some

/-- `some` of the bits if every letter is a bit, else `none`. -/
def allSome : List (Option Bool) → Option (List Bool)
  | [] => some []
  | none :: _ => none
  | some b :: rest => (b :: ·) <$> allSome rest

/-- Read bits up to the first separator, then the rest must be bits. -/
def decodePair : List (Option Bool) → Option (List Bool × List Bool)
  | [] => none
  | none :: rest => (fun w => ([], w)) <$> allSome rest
  | some b :: rest => (fun p => (b :: p.1, p.2)) <$> decodePair rest

theorem allSome_map_some (w : List Bool) : allSome (w.map some) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [allSome, ih]

theorem decodePair_encodePair (x w : List Bool) :
    decodePair (encodePair (x, w)) = some (x, w) := by
  induction x with
  | nil => simp [encodePair, decodePair, allSome_map_some]
  | cons b x ih => simp_all [encodePair, decodePair]

theorem encodePair_length (x w : List Bool) :
    (encodePair (x, w)).length = x.length + w.length + 1 := by
  simp [encodePair]
  omega

def pairEnc : Encoding (List Bool × List Bool) (Option Bool) where
  encode := encodePair
  decode := decodePair
  decode_encode p := decodePair_encodePair p.1 p.2

/-! ## The classes -/

/-- `L` is decided by a polynomial-time machine. -/
def InP (L : Language Bool) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime listBoolEnc.encode encodingBoolBool.encode f) ∧
    ∀ x, x ∈ L ↔ f x = true

/-- `L` has a polynomial-time verifier with polynomially short certificates. -/
def InNP (L : Language Bool) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime pairEnc.encode encodingBoolBool.encode V) ∧
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true

def PClass : Set (Language Bool) := {L | InP L}

def NPClass : Set (Language Bool) := {L | InNP L}

/-- **The P vs NP question**, as a Lean proposition. Clay's prize is for a
published, generally accepted proof that P = NP or that P ≠ NP in Cook's sense;
this proposition is proved equivalent to Cook's statement in his one-tape model over every
finite alphabet (`Cook.PvsNP_iff`, `CookMain.lean`). It is also proved equal to
cslib-frontier's multi-tape statement (`NPBridge.PvsNP_iff_cslib`). -/
def PvsNP : Prop := PClass = NPClass

end PNP
