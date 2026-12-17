/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.NPConv
public import PNP.TM2Recode
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Complexity.Classes.NP.StrictVerifier
public import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

/-!
# Our NP is cslib-frontier's NP

cslib-frontier's `NP enc` asks for a polynomial-time verifier on `delimit x ++ w` whose
certificates have length exactly `p(|x|)`. Ours (`InNP`) asks for a Mathlib stack machine on the
three-letter pair encoding, with certificates of length at most `q(|x|)`.

* Ours ⊆ theirs: our verifier is polynomial-time in their model (`NPConv.verifier_polyTime`); add
  the length check `|w| ≤ q(|x|)` (`NPConv.guard_polyTime`); cslib-frontier's
  `mem_NP_of_check` pads short certificates to the exact length.
* Theirs ⊆ ours: guard their verifier by its exact-length check (`strictVerifier`), convert our
  pair encoding to theirs (`NPConv.toProd`), compile to a Mathlib machine with a binary input
  (`exists_tm2ComputableInPolyTime`), and let it read our three letters directly
  (`TM2Recode.recode_input`).

Main result: `NPClass_eq_cslibNP`. With `PClass_eq_cslibP`, our `PvsNP` is cslib-frontier's
`P encId = NP encId` (`PvsNP_iff_cslib`).

What this does NOT prove: anything about whether P equals NP. The match with Cook's exact model
(one-tape machines; cslib-frontier's are multi-tape) is proved later, in `CookMain.lean`
(`Cook.PvsNP_iff`).
-/

@[expose] public section

namespace PNP.NPBridge

open Turing.MultiTapeTM NPConv

/-- A polynomial-time verifier in cslib-frontier's sense is a verifier machine in ours. -/
theorem verifier_tm2 {V : List Bool × List Bool → Bool}
    (h : ComputableInPolyTime V theirPair Cslib.Encoding.encBool) :
    Nonempty (Turing.TM2ComputableInPolyTime pairEnc.encode
      Computability.encodingBoolBool.encode V) := by
  obtain ⟨M, -⟩ := (h.comp toProd).exists_tm2ComputableInPolyTime
  exact TM2Recode.recode_input code2 2 code2_length M

/-- **Our NP is cslib-frontier's NP** (on bit strings, each encoded as itself). -/
theorem NPClass_eq_cslibNP : NPClass = Cslib.Complexity.NP CslibBridge.encId := by
  refine Set.ext fun L => ⟨fun ⟨V, q, ⟨h⟩, hL⟩ => ?_, fun hA => ?_⟩
  · exact Cslib.Complexity.mem_NP_of_check (p := q) Decoder.bits
      (guard_polyTime q (verifier_polyTime h))
      (fun x w hw => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        exact (hL x).2 ⟨w, hw⟩)
      (fun x hx => by
        obtain ⟨w, hw, hV⟩ := (hL x).1 hx
        exact ⟨w, by simp [hw, hV], hw⟩)
  · obtain ⟨p, V, hV, hver⟩ := Cslib.Complexity.mem_NP.1 hA
    refine ⟨Cslib.Complexity.strictVerifier CslibBridge.encId p V, p,
      verifier_tm2 (Cslib.Complexity.computableInPolyTime_strictVerifier _ p hV), fun x => ?_⟩
    refine (hver.exists_strictVerifier_eq_true_iff x).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (Cslib.Complexity.length_eq_of_strictVerifier_eq_true hw).le, hw⟩
    · rintro ⟨w, -, hw⟩
      exact ⟨w, hw⟩

/-- **Our P vs NP statement is cslib-frontier's**, on bit strings. -/
theorem PvsNP_iff_cslib :
    PvsNP ↔ Cslib.Complexity.P CslibBridge.encId = Cslib.Complexity.NP CslibBridge.encId := by
  rw [PvsNP, CslibBridge.PClass_eq_cslibP, NPClass_eq_cslibNP]
  exact Iff.rfl

end PNP.NPBridge
