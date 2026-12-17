/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
import PNP.MoreReuse.LineReads

/-!
# Padding a formula with controlled fan-out

The padding chain and its cap of two reads per gate come from `exists_double_chain` in
`PNP/MoreReuse/LineReads.lean`.
-/

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse

/-- Pad a formula for any Boolean function with exactly `k` reused gates, each read twice. -/
public theorem exists_padded_circuit {n : ℕ} (f : BooleanFunction n) (k : ℕ) :
    ∃ c : Circuit signature n 1, c.Computes interpretation (single f) ∧
      (reusedGates c).card = k ∧ (∑ g ∈ reusedGates c, readCount c (.gate g)) = 2 * k := by
  obtain ⟨c, hc, hcard, hmax, _⟩ := PNP.MoreReuse.exists_double_chain f k
  refine ⟨c, hc, hcard, ?_⟩
  calc
    _ = ∑ _g ∈ reusedGates c, 2 :=
      Finset.sum_congr rfl fun g hg => le_antisymm (hmax g) (Finset.mem_filter.mp hg).2
    _ = _ := by simp [hcard, Nat.mul_comm]

end PNP.ReuseMass

