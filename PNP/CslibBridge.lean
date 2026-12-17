/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.FiniteAlphabet
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.TM2.Reverse.Transfer

/-!
# Our P is cslib-frontier's P

cslib-frontier (Apache-2.0, pinned in `lakefile.toml`) defines P with its own multi-tape Turing
machines, over binary words, following Arora and Barak. It also proves
`Turing.MultiTapeTM.computableInPolyTime_iff_tm2`: a function is polynomial-time on its machines
exactly when some Mathlib stack machine computes it in polynomial time **with a finite alphabet on
every stack**.

Our `InP` asks for a Mathlib stack machine but only a finite input alphabet. `FiniteAlphabet.lean`
shows that is the same thing (`InP_iff_finite`). Putting the two together:

* `PClass_eq_cslibP`: our `PClass` equals cslib-frontier's `P` on bit strings (each bit string
  encoded as itself).

So every theorem cslib-frontier proves about its `P` on bit strings now applies to ours.

NP is bridged separately in `NPBridge.lean`. What this does NOT prove: anything about P vs NP, or
the match with Cook's one-tape model (cslib-frontier's machines are multi-tape).
-/

@[expose] public section

namespace PNP.CslibBridge

open Computability

/-- Bit strings, encoded as themselves (cslib-frontier's form: an embedding into `List Bool`). -/
abbrev encId : List Bool ↪ List Bool := Function.Embedding.refl _

/-- Our polynomial-time machines (with Bool answers) are exactly cslib-frontier's. -/
theorem polyTime_iff (f : List Bool → Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime listBoolEnc.encode encodingBoolBool.encode f) ↔
      Turing.MultiTapeTM.ComputableInPolyTime f encId Cslib.Encoding.encBool := by
  rw [Turing.MultiTapeTM.computableInPolyTime_iff_tm2]
  constructor
  · rintro ⟨h⟩
    obtain ⟨h', hfin, -⟩ := FiniteAlphabet.exists_finite_alphabets h
    exact ⟨h', hfin⟩
  · rintro ⟨h, -⟩
    exact ⟨h⟩

/-- **Our P is cslib-frontier's P** (on bit strings, each encoded as itself). -/
theorem PClass_eq_cslibP : PClass = Cslib.Complexity.P encId :=
  Set.ext fun _ => (exists_congr fun f => and_congr_left fun _ => polyTime_iff f).trans
    Cslib.Complexity.mem_P.symm

end PNP.CslibBridge
