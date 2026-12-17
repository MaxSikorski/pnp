/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
import PNP.ReuseMass.Pieces
import PNP.ReuseMass.Shrinkage
import PNP.ReuseMass.Arithmetic
import PNP.ReuseMass.Padding

/-!
# Reuse mass: an additive price for reuse

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse a gate?),
guess and check (`LimitedReuse.lean`, `MoreReuse.lean`) pays `2 ^ b` and stops near `b = 35 m / 99`.
Here we pay the *reuse mass*, the number `b` of reused gates plus their total number `M` of reads
(`reusedFanOut`). Cut the circuit at its reused gates and at every gate both of whose arguments
are reachable from them; this cut is fixed by the wiring and has at most `b + M` gates. Each piece
is a formula over the inputs and at most two cut values, so it has at most four cofactors, and the
leaves of all of them together number at most `4 * (2 * S + 1)`. For the branch the restriction
selects, its cost is at most the sum of the costs of all cofactors of all pieces; summing before
averaging over the restriction removes the `2 ^ b`, and cslib-frontier's one-round shrinkage
estimate and MCSP sparsity then give, for `r ≤ m` restriction rounds at the cubic cutoff
`polynomialRestrictionCutoff 16` (with `m > 32`) and `D(m)` the bit bound on circuit descriptions,
`N * 2 ^ (-32 r) ≤ 4 * (19 / 2 ^ 48) ^ r * (2 * S + 1) + 32 * (b + M) + 16 + D(m)`. (Here "read"
means an argument slot or an output, and leaves are input leaves; two slots carrying the same cut
value give fewer cofactors, so four is an upper bound.)

At `m = 396 u` with `u ≥ 2` and reuse mass at most `2 ^ (300 u - 7)` (about `N ^ 0.757`), this
gives `N ^ 13 ≤ S ^ 12` (`pow_thirteen_le_of_reuseMass`). That covers circuits with `m ^ 2` reused
gates if read few times in all (`exists_circuit_reusedGates_eq_sq`). We checked our argument
the day we wrote it (2026-12-09) and found no gap. Our search found no published statement of
this exact result, but priority is not checked. The `m ^ 2` target is the same `N ^ (13 / 12)` bound
for circuits with up to `m ^ 2` reused gates and no limit on how often each is read.

Checked by hand, not in Lean: the merge-tree oracle circuits behind
`PNP.Locality.not_MCSPHardLocal` have reuse mass at least a constant times `N` for all large `m`,
far above this cap, and the argument fails if one of their validity queries is a free gate, so the
locality barrier does not refute it. NOT proved: the `m ^ 2` target with unbounded fan-out,
`MCSPHard`, any bound for circuits whose reuse mass is above the cap `2 ^ (300 u - 7)` (about
`N ^ 0.757`), and anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.LimitedReuse

/-- The reuse mass of a circuit minus its reused-gate count: the total number of times its reused
gates are read (argument slots and outputs, as `readCount` counts them). -/
def reusedFanOut {σ : Signature} {n m : ℕ} (c : Circuit σ n m) : ℕ :=
  ∑ g ∈ reusedGates c, readCount c (.gate g)

private theorem shrinkage_bound {m : ℕ} (hm : 32 < m) (r : ℕ) (hr : r ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m))) :
    (2 : ℚ≥0) ^ m * ((2 ^ 32)⁻¹) ^ r ≤
      4 * (19 / 2 ^ 48) ^ r * (2 * c.size + 1) +
      32 * ((reusedGates c).card + reusedFanOut c : ℕ) + 16 +
      computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  obtain ⟨ι, inst, F, count, leaves, determines⟩ := exists_fixed_cofactors c hc
  have shrink := fixed_family_shrinkage hm r hr F determines
  let mass := (reusedGates c).card + reusedFanOut c
  have hcount : (Fintype.card ι : ℚ≥0) ≤ 4 * mass + 2 := by exact_mod_cast count
  have hleaves : ((∑ i, (F i).leafSize : ℕ) : ℚ≥0) ≤ 4 * (2 * c.size + 1) := by
    exact_mod_cast leaves
  apply shrink.trans
  apply add_le_add_left
  calc
    _ ≤ (19 / (2 : ℚ≥0) ^ 48) ^ r * (4 * (2 * c.size + 1)) + 8 * (4 * mass + 2) := by gcongr
    _ = _ := by dsimp only [mass]; ring

/-- **Reuse mass.** For `u ≥ 2`, every De Morgan circuit deciding the `2 ^ (396 u)`-bit MCSP slice
at the cubic cutoff whose reused gates number `b` and are read `M` times in all, with
`b + M ≤ 2 ^ (300 u - 7)`, has `S` gates with `(2 ^ (396 u)) ^ 13 ≤ S ^ 12`. -/
theorem pow_thirteen_le_of_reuseMass (u : ℕ) (hu : 2 ≤ u) (c : Circuit signature (2 ^ (396 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (396 * u))))
    (hb : (reusedGates c).card + reusedFanOut c ≤ 2 ^ (300 * u - 7)) :
    (2 ^ (396 * u) : ℕ) ^ 13 ≤ c.size ^ 12 := by
  exact pow_thirteen_of_shrinkage u c.size _ hu hb
    (shrinkage_bound (by omega) (3 * u) (by omega) c hc)

/-- The same, as an infinitely-often statement in `m`. -/
theorem frequently_pow_thirteen_le_of_reuseMass :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M m)) →
        (reusedGates c).card + reusedFanOut c ≤ 2 ^ (300 * (m / 396) - 7) →
          (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  apply frequently_atTop.2
  intro n
  let u := max 2 n
  have hu : 2 ≤ u := le_max_left _ _
  have hn : n ≤ u := le_max_right _ _
  refine ⟨396 * u, by omega, fun c hc hb => pow_thirteen_le_of_reuseMass u hu c hc ?_⟩
  simpa using hb

/-- **Non-vacuity at `m ^ 2` reused gates.** For `u ≥ 2` some circuit deciding the `2 ^ (396 u)`-bit
slice has exactly `(396 u) ^ 2` reused gates and reuse mass within the cap (a formula's circuit
followed by a chain of gates `z ∧ z`, each reading its predecessor in both slots; every gate of
the chain but the last is read twice). -/
theorem exists_circuit_reusedGates_eq_sq (u : ℕ) (hu : 2 ≤ u) :
    ∃ c : Circuit signature (2 ^ (396 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (396 * u))) ∧
        (reusedGates c).card = (396 * u) ^ 2 ∧
          (reusedGates c).card + reusedFanOut c ≤ 2 ^ (300 * u - 7) := by
  obtain ⟨c, hc, hcard, hreads⟩ :=
    exists_padded_circuit (PNP.MoreReuse.M (396 * u)) ((396 * u) ^ 2)
  refine ⟨c, hc, hcard, ?_⟩
  change reusedFanOut c = 2 * (396 * u) ^ 2 at hreads
  rw [hcard, hreads]
  calc
    _ = (3 * 396 ^ 2) * u ^ 2 := by ring
    _ ≤ 2 ^ 19 * (2 ^ u) ^ 2 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
    _ = 2 ^ (19 + u * 2) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end PNP.ReuseMass
