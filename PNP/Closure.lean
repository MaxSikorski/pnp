/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Basic
public import Mathlib.Logic.Equiv.Bool

/-!
# Closure properties of P

* `compl_mem_PClass`: P is closed under complement. A machine that decides `L` also decides the
  complement once its two output symbols are relabelled (the same as swapping accept and reject).

Lance Fortnow wrote (Computational Complexity blog, 2026-06-10) that he could not get an AI to
produce a Lean proof of this; in our setup it is short because Mathlib's machines may relabel
their output alphabet. Nothing here is a result about P vs NP.
-/

@[expose] public section

namespace PNP
open Computability

/-- P is closed under complement: relabel the machine's two output symbols. -/
theorem compl_mem_PClass {L : Language Bool} (h : L ∈ PClass) :
    {x : List Bool | x ∉ L} ∈ PClass := by
  obtain ⟨f, ⟨M⟩, hf⟩ := h
  refine ⟨fun x => !f x, ⟨{ M with
    outputAlphabet := M.outputAlphabet.trans Equiv.boolNot
    outputsFun := fun a => by
      have := M.outputsFun a
      simpa [encodingBoolBool, encodeBool, Equiv.boolNot] using this }⟩, fun x => ?_⟩
  change x ∉ L ↔ (!f x) = true
  rw [hf x]
  cases f x <;> simp

end PNP
