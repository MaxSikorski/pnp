/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
import PNP.ReuseMass.Chain

/-!
# An AND chain with one distinguished gate

Start at the output of a double negation of a formula. Each AND reads the current output
and either that same output again or the fixed gate `z`. The first slot replaces the old
output read, so only the gate on the second slot gains a read. Double reads may come before
or after the run of ANDs with `z`.
-/

namespace PNP.ReuseMass.Hybrid

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse

variable {m : ℕ}

/-- For a function of any arity, take `a` double reads, `h` ANDs with a single gate `z`, then
`b` double reads. The `a + b` reused gates besides `z` are read exactly twice each. -/
public theorem exists_chain_circuit (f : BooleanFunction m) (a h b : ℕ) (hh : 0 < h) :
    ∃ c : Circuit signature m 1, c.Computes interpretation (single f) ∧
      (reusedGates c).card = a + b + 1 ∧
      ∃ z ∈ reusedGates c, readCount c (.gate z) = h + 1 ∧
        ∀ g ∈ reusedGates c, g ≠ z → readCount c (.gate g) = 2 := by
  obtain ⟨c, hc, hcard, _, hz⟩ :=
    exists_chain f a h b hh (fun _ => True) (fun _ _ => trivial) (by intros; trivial)
  exact ⟨c, hc, hcard, hz⟩

end PNP.ReuseMass.Hybrid
