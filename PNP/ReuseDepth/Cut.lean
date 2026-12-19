/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse.GuessCheck
public import PNP.CutWidth
import all PNP.CutWidth

/-!
# Expanding gates with no shared inputs

We use the cut congruence in `CutWidth.lean` on each wire feeding the gate.
-/

namespace PNP.ReuseDepth

open Cslib.Circuits Cslib.Circuits.Boolean
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth

/-- With no cut sources on the incoming wires, the guesses cannot affect the expansion. -/
public theorem expand_of_empty_sources {n : ℕ} (c : Circuit signature n 1) (g : Fin c.size)
    (h : ∀ a, cutSources c ((c.program.lines g).wires a) = ∅) (τ ν : reusedGates c → Bool) :
    expand c (reusedGates c) τ g = expand c (reusedGates c) ν g := by
  simp only [expand]
  congr 1
  funext a
  exact cut_congr c τ ν _ (fun j hj => by simp [h a] at hj)

end PNP.ReuseDepth
