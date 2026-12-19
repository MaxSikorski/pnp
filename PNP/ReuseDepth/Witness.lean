/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Hybrid
public import PNP.ReuseDepth.TrueChain

/-!
# A circuit with many reads and a wide cut

When we share `m ^ 2` constants, every set of at most `m / 6` heavy gates leaves a light
constant with at least `2 ^ m` reads. The output's cut contains every shared constant.
-/

namespace PNP.ReuseDepth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse PNP.CutWidth PNP.ReuseMass

/-- The padding works for every Boolean function on `2 ^ m` inputs when `m` is positive. -/
public theorem exists_chain_beyond_caps (m : ℕ) (hm : 1 ≤ m) (f : BooleanFunction (2 ^ m)) :
    ∃ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single f) ∧
        (∀ g ∈ reusedGates c, ∀ i, cutSources c ((c.program.lines g).wires i) = ∅) ∧
        (reusedGates c).card = m ^ 2 ∧
        (∀ g ∈ reusedGates c, 2 ^ m ≤ readCount c (.gate g)) ∧
        m < 3 * (reusedGates c).card ∧
        2 ^ (300 * (m / 396) - 7) < (reusedGates c).card + reusedFanOut c ∧
        (∀ k, CutWidthLE c k → m ^ 2 ≤ k) ∧
        (∀ H ⊆ reusedGates c, 6 * H.card ≤ m → 2 ^ (86 * (m / 564)) < 128 * lightMass c H) := by
  have hN : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) _
  obtain ⟨c, hc, hcard, hv, hr⟩ := exists_true_chain f (2 ^ m) (m ^ 2) hN
  have hsq : m ≤ m ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨c, hc, ?_, hcard, hr, by omega, ?_, ?_, ?_⟩
  · intro g hg i
    have h := Nat.zero_lt_of_lt i.isLt
    rw [(hv g hg).1] at h
    exact (Nat.not_lt_zero _ h).elim
  · obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < (reusedGates c).card by omega)
    have hfan : readCount c (.gate g) ≤ reusedFanOut c :=
      Finset.single_le_sum (f := fun j => readCount c (.gate j)) (fun _ _ => Nat.zero_le _) hg
    have hread := hr g hg
    have hpow : (2 : ℕ) ^ (300 * (m / 396) - 7) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro k hk
    rw [← hcard]
    exact (Finset.card_le_card (fun g hg => (hv g hg).2)).trans hk.1
  · intro H _ hH
    obtain ⟨g, hg⟩ := Finset.sdiff_nonempty_of_card_lt_card
      (show H.card < (reusedGates c).card by omega)
    have hlight : 1 + readCount c (.gate g) ≤ lightMass c H :=
      Finset.single_le_sum (f := fun j => 1 + readCount c (.gate j))
        (fun _ _ => Nat.zero_le _) hg
    have hread := hr g (Finset.mem_sdiff.mp hg).1
    have hpow : (2 : ℕ) ^ (86 * (m / 564)) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

end PNP.ReuseDepth
