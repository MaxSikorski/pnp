/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CslibBridge
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString

/-!
# Converting between our pair encoding and cslib-frontier's

Our verifiers (`InNP`) read a pair `(x, w)` as `x`, a separator, then `w`, over the three letters
`Option Bool` (`pairEnc`). cslib-frontier's verifiers read the binary word
`encProd encId encBits (x, w) = delimit x ++ w`, where `delimit` tags every bit with a leading
`true` and ends with `false`.

Writing each of our letters as two bits (`code2`: a bit `b` as `[true, b]`, the separator as
`[false, false]`) gives `delimit x ++ false :: (w tagged)`, so the conversion to theirs is: keep the
delimited first part, drop one bit, untag the rest.

Main results:

* `toProd`: from our pair written in bits (`encPairBits`) to theirs, in polynomial time.
* `verifier_polyTime`: a verifier machine in our sense is a polynomial-time verifier in theirs.
* `guard_polyTime`: adding the certificate-length check `|w| ≤ q(|x|)` keeps polynomial time.

Nothing here is about P vs NP.
-/

@[expose] public section

namespace PNP.NPConv

open Turing.MultiTapeTM

/-- cslib-frontier's encoding of a verifier's input `(x, w)`: `delimit x ++ w` (exactly the encoding
in its `NP encId`). -/
abbrev theirPair : List Bool × List Bool ↪ List Bool :=
  Cslib.Encoding.encProd CslibBridge.encId Turing.MultiTapeTM.encBits

/-- Two bits per letter of our pair alphabet. -/
def code2 : Option Bool → List Bool
  | some b => [true, b]
  | none => [false, false]

theorem code2_length (g : Option Bool) : (code2 g).length = 2 := by
  cases g <;> rfl

/-- Read pairs of bits back into letters: the inverse of `flatMap code2`. -/
def uncode2 : List Bool → List (Option Bool)
  | a :: b :: rest => (if a then some b else none) :: uncode2 rest
  | _ => []

theorem uncode2_flatMap_code2 (l : List (Option Bool)) : uncode2 (l.flatMap code2) = l := by
  induction l with
  | nil => rfl
  | cons g l ih => cases g <;> simp [code2, uncode2, ih]

theorem code2_injective : Function.Injective code2 := by
  intro a b h
  cases a <;> cases b <;> simp_all [code2]

theorem encPairBits_injective :
    Function.Injective fun p : List Bool × List Bool => (pairEnc.encode p).flatMap code2 := by
  intro p p' h
  apply pairEnc.encode_injective
  simpa only [uncode2_flatMap_code2] using congrArg uncode2 h

/-- Our pair encoding, written in bits. -/
def encPairBits : List Bool × List Bool ↪ List Bool :=
  ⟨fun p => (pairEnc.encode p).flatMap code2, encPairBits_injective⟩

/-- Each bit tagged by a leading `true`. -/
abbrev tagged (w : List Bool) : List Bool := w.flatMap fun b => [true, b]

theorem undelimit_tagged (w : List Bool) : Cslib.Encoding.undelimit (tagged w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa using ih

theorem encPairBits_apply (p : List Bool × List Bool) :
    encPairBits p = Cslib.Encoding.delimit p.1 ++ false :: tagged p.2 := by
  obtain ⟨x, w⟩ := p
  change (x.map some ++ none :: w.map some).flatMap code2 = _
  simp [Cslib.Encoding.delimit, List.flatMap_map, code2]

/-- The word-level conversion from our pair in bits to theirs. -/
def convWord (s : List Bool) : List Bool :=
  Cslib.Encoding.delimit (Cslib.Encoding.undelimit s) ++
    Cslib.Encoding.undelimit (Cslib.Encoding.dropDelimited (Cslib.Encoding.dropDelimited s))

theorem convWord_encPairBits (p : List Bool × List Bool) :
    convWord (encPairBits p) = theirPair p := by
  rw [encPairBits_apply, convWord, Cslib.Encoding.undelimit_delimit_append,
    Cslib.Encoding.dropDelimited_delimit_append, Cslib.Encoding.dropDelimited_false_cons,
    undelimit_tagged]
  rfl

/-- From our pair written in bits to cslib-frontier's pair encoding, in polynomial time. -/
theorem toProd :
    ComputableInPolyTime (fun p : List Bool × List Bool => p) encPairBits
      theirPair := by
  have hconv : ComputableInPolyTime convWord encBits encBits :=
    ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.delimit.comp ComputableInPolyTime.undelimit)
      (ComputableInPolyTime.undelimit.comp
        (ComputableInPolyTime.dropDelimited.comp ComputableInPolyTime.dropDelimited))
  have hexpose : ComputableInPolyTime (⇑encPairBits) encPairBits encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (hconv.comp hexpose).of_enc_eq fun p => (convWord_encPairBits p).symm

/-- The letter encoding used when running our verifier machine in their model. -/
def encLetter : Option Bool ↪ List Bool := ⟨code2, code2_injective⟩

/-- A tagged-and-delimited letter `some b`. -/
def someWord (b : Bool) : List Bool := Cslib.Encoding.delimit (code2 (some b))

/-- Our pair, written as a framed list of letters (the bridge's input word), as a function of the
pair. -/
def framedWord (p : List Bool × List Bool) : List Bool :=
  p.1.flatMap someWord ++ (Cslib.Encoding.delimit (code2 none) ++ p.2.flatMap someWord)

theorem encList_encodePair (p : List Bool × List Bool) :
    Cslib.Encoding.encList encLetter (pairEnc.encode p) = framedWord p := by
  obtain ⟨x, w⟩ := p
  change (x.map some ++ none :: w.map some).flatMap _ = _
  simp [framedWord, List.flatMap_map, encLetter, Function.comp_def]
  rfl

theorem framedWord_polyTime : ComputableInPolyTime framedWord theirPair encBits := by
  have hsome : ComputableInPolyTime (fun q : (List Bool × List Bool) × Bool => someWord q.2)
      (Cslib.Encoding.encProd theirPair Cslib.Encoding.encBool) encBits :=
    (ComputableInPolyTime.of_finite someWord).comp (ComputableInPolyTime.snd _ _)
  have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => p.1) theirPair
      (Cslib.Encoding.encList Cslib.Encoding.encBool) :=
    ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2) theirPair
      (Cslib.Encoding.encList Cslib.Encoding.encBool) :=
    ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.flatMapToBitsWithInput h1 hsome)
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const _)
      (ComputableInPolyTime.flatMapToBitsWithInput h2 hsome))

/-- A verifier machine in our sense is a polynomial-time verifier in cslib-frontier's sense. -/
theorem verifier_polyTime {V : List Bool × List Bool → Bool}
    (h : Turing.TM2ComputableInPolyTime pairEnc.encode Computability.encodingBoolBool.encode V) :
    ComputableInPolyTime V theirPair Cslib.Encoding.encBool := by
  obtain ⟨h', hfin, -⟩ := FiniteAlphabet.exists_finite_alphabets h
  have := hfin
  have hb : Function.Injective Computability.encodingBoolBool.encode :=
    Computability.encodingBoolBool.encode_injective
  have hf := h'.computableInPolyTime_encList (encA := encLetter) (encB := encFinEnum Bool)
    pairEnc.encode_injective hb
  have hin : ComputableInPolyTime (fun p : List Bool × List Bool => p) theirPair
      ((⟨pairEnc.encode, pairEnc.encode_injective⟩ : List Bool × List Bool ↪ _).trans
        (Cslib.Encoding.encList encLetter)) :=
    framedWord_polyTime.of_enc_eq fun p => encList_encodePair p
  obtain ⟨_, hout⟩ :=
    trans_encList_polyTime (⟨Computability.encodingBoolBool.encode, hb⟩ : Bool ↪ List Bool)
      (encFinEnum Bool)
  exact ((hout.comp hf).comp hin).of_enc_eq fun _ => rfl

/-- The certificate-length check `|w| ≤ q(|x|)` keeps a verifier polynomial-time. -/
theorem guard_polyTime (q : Polynomial ℕ) {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V theirPair Cslib.Encoding.encBool) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (p.2.length ≤ q.eval p.1.length) && V p)
      theirPair Cslib.Encoding.encBool := by
  have hlen2 : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length) theirPair
      encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ _)
  have hlen1 : ComputableInPolyTime (fun p : List Bool × List Bool => q.eval p.1.length)
      theirPair encUnary :=
    (ComputableInPolyTime.unary_eval q).comp
      (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_le' hlen2 hlen1) hV

end PNP.NPConv
