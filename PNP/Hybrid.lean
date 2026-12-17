/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseMass
import PNP.ReuseMass.Shrinkage
import PNP.Hybrid.Marks
import PNP.Hybrid.Pieces
import PNP.Hybrid.Arithmetic
import PNP.Hybrid.Chain

/-!
# Hybrid reuse at the cubic MCSP cutoff

Guess the values of a set `H` of heavy gates among the reused gates `R` of a De Morgan circuit
deciding the `2 ^ m`-bit MCSP slice. There is no limit on how often a heavy gate is read.
Make one copy per guess. In each copy replace every heavy read, including an output, by
a fresh constant. Keep each heavy gate's defining operation and check it against the guess.
AND the checks with the output and OR the copies. Only copies of the light gates `R \ H` are
reused. A check reads the defining gate once and adds no reads of primary inputs.

Write `h = H.card`, `ℓ = lightMass c H`, `S = c.size`, `T = 2 S + 1`, `a = 19 / 2 ^ 48` and
`D = computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`. In plain words, `2 ^ D`
bounds how many truth tables have a circuit no bigger than the cubic cutoff, so `D` is roughly
the number of bits needed to write such a circuit down. `T` bounds how often a circuit of `S`
gates reads the table: each gate reads at most two wires and the output is read once. A round
fixes a pseudorandom part of the table bits (cslib-frontier's polynomial restriction), and
`a ^ r` is the factor by which `r` rounds are expected to shrink a formula's leaf count.
Counted by hand, the copies together have reuse mass at most `2 ^ h * ℓ` and at most
`2 ^ h * T` primary-input reads. The budget for `m > 32` and `r ≤ m` rounds is

`2 ^ m * (2 ^ (-32)) ^ r ≤ 4 * 2 ^ h * a ^ r * T + 32 * 2 ^ h * ℓ + 16 + D`.

The left side is about how many table bits are expected to stay free after `r` rounds. Cut the
computation at its shared gates; fixing the values at each cut turns every piece into a formula
over the table, and these fixed formulas are its cofactors. The shrinkage estimate is applied
once, to a single list of at most `4 * 2 ^ h * ℓ + 2` cofactors for the whole computation, not
copy by copy. Each cofactor adds at most `8` beyond its shrunk size, so the `16` is paid once.
In the assembled circuit the `+ 2` is its two output cofactors. Without building that circuit,
one can work with the guessed pieces of `c` directly: the first light gate needs one cofactor,
not four, and that saving pays for the two output cofactors of each guess.

With `H = ∅` the budget is the reuse-mass inequality of `ReuseMass.lean`. With `H = R` it charges
only for guess and check; by hand (`19 ^ 3 < 2 ^ 13`, `m = 99 t`, `3 t` rounds) it gives the
exponents that `MoreReuse.lean` proves at its two caps. Only `hybrid_budget`, with `H`, `m` and
`r` free, specializes to both earlier rungs. The particular caps in `pow_thirteen_hybrid` contain
neither earlier regime: at most `m / 6` heavy gates and light mass at most `2 ^ (86 u - 7)`,
about `N ^ 0.152 / 128` for `N = 2 ^ m`, against reuse mass up to about `N ^ 0.757` in
`ReuseMass.lean` and up to `26 m / 99` or `m / 3` reused gates of unbounded fan-out in
`MoreReuse.lean`. Its two pure corners are already known. With `H = R` it lies inside
`LimitedReuse.pow_seven_le_of_reusedGates` for large `m`, which gives the better exponent
`7 / 6`. With `H = ∅` it lies inside the reuse-mass cap, as a stated theorem at arities that are
multiples of `18612`. What is new is the mixed case: up to `m / 6` gates of unbounded fan-out
together with light reuse (`exists_circuit_beyond_both_caps`).

We sketched the hybrid in one unverified line on 2026-12-09. The same day we checked
the exponent and added the heavy consistency checks and the stop at each heavy cut.
We then worked out a statement. On 2026-12-12 we froze the statement before writing
its proofs.
Whether it is already in the literature was not checked.

Locality check (by hand), for `hybrid_budget` at `m = 792` with `s` the cubic cutoff
(`Nat.log 2 s = 81`). It says nothing about the caps of `pow_thirteen_hybrid`, which start at
`m = 564 * 138 = 77832`. The merge tree behind `PNP.Locality.not_MCSPHardLocal` then uses six
levels of 81 bits, so one bottom validity query reads `2 ^ 306` table bits. Its fixed header
leaves at most `2 ^ D` passing patterns, including the easy completion (every free table bit
set to `0`, which the slice accepts). After one round the expected number of table bits the
query still depends on is at least `2 ^ 274 - D > 2 ^ 273`. Guessing the two header constants
leaves zero light mass in this single query, but pricing it and the constants as three gates
would allow just seven primary-input reads (`T = 2 S + 1` at `S = 3`, which assumes each gate
reads at most two wires). So this step of the argument fails for oracle gates: the argument
does not prove the false `MCSPHardLocal`, and the locality barrier does not rule it out. This
does not show the bound is true. The whole merge-tree circuit is far outside the caps anyway:
counting oracle-gate reads as `readCount` counts reads, each non-root state bit is read by all
`stateWidth` parent queries (about `2 ^ 164` of them).

The lower bound holds only under the structural caps of `pow_thirteen_hybrid`. NOT proved: any
bound for circuits outside those caps (more than `m / 6` guessed gates, or light mass above
`2 ^ (86 u - 7)`, about `N ^ 0.15`), `MCSPHard`, any lower bound for unrestricted circuits, or
anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.LimitedReuse

/-- The number of reused gates outside `H` plus their total reads, counting each argument slot
and each output as in `readCount`. Gates in `H` contribute nothing. -/
def lightMass {n : ℕ} (c : Circuit signature n 1) (H : Finset (Fin c.size)) : ℕ :=
  ∑ g ∈ (reusedGates c \ H), (1 + readCount c (.gate g))

/-- **Hybrid budget.** Choose any heavy subset `H` of the reused gates and any number `r ≤ m`
of rounds of pseudorandom fixing of table bits.
Multiplying by `2 ^ (48 * r)` keeps the inequality in naturals even when `m < 32 * r`. -/
theorem hybrid_budget {m : ℕ} (hm : 32 < m) (r : ℕ) (hr : r ≤ m)
    (c : Circuit signature (2 ^ m) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M m)))
    (H : Finset (Fin c.size)) (hH : H ⊆ reusedGates c) :
    2 ^ (m + 16 * r) ≤ 4 * 2 ^ H.card * 19 ^ r * (2 * c.size + 1) +
      (32 * 2 ^ H.card * lightMass c H + 16 +
        computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)) * 2 ^ (48 * r) := by
  obtain ⟨ι, inst, F, count, leaves, determines⟩ := Hybrid.exists_guessed_cofactors c H hc hH
  have shrink := fixed_family_shrinkage hm r hr F determines
  let D := computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)
  have hcount : (Fintype.card ι : ℚ≥0) ≤ 4 * 2 ^ H.card * lightMass c H + 2 := by
    exact_mod_cast count
  have hleaves : ((∑ i, (F i).leafSize : ℕ) : ℚ≥0) ≤
      4 * 2 ^ H.card * (2 * c.size + 1) := by exact_mod_cast leaves
  have bound : (2 : ℚ≥0) ^ (m + 16 * r) ≤ 4 * 2 ^ H.card * 19 ^ r * (2 * c.size + 1) +
      (32 * 2 ^ H.card * lightMass c H + 16 + D) * 2 ^ (48 * r) := by
    calc
      _ = (2 : ℚ≥0) ^ m * ((2 ^ 32)⁻¹) ^ r * 2 ^ (48 * r) := by
        rw [pow_add, mul_assoc, inv_pow, ← pow_mul, show 48 * r = 32 * r + 16 * r by omega,
          pow_add _ (32 * r), inv_mul_cancel_left₀ (by positivity)]
      _ ≤ (((19 : ℚ≥0) / 2 ^ 48) ^ r * (∑ i, (F i).leafSize : ℕ) + 8 * Fintype.card ι + D) *
          2 ^ (48 * r) := mul_le_mul_of_nonneg_right shrink (by positivity)
      _ ≤ (((19 : ℚ≥0) / 2 ^ 48) ^ r * (4 * 2 ^ H.card * (2 * c.size + 1)) +
          8 * (4 * 2 ^ H.card * lightMass c H + 2) + D) * 2 ^ (48 * r) := by gcongr
      _ = _ := by
        rw [add_mul, add_mul, div_pow, ← pow_mul, mul_right_comm (_ / _) _ _,
          div_mul_cancel₀ _ (by positivity)]
        ring
  exact_mod_cast bound

/-- **Hybrid reuse.** For `u ≥ 138` write `m = 564 u` (so `m ≥ 77832`) and `N = 2 ^ m`. Every
De Morgan circuit deciding the `N`-bit MCSP slice at the cubic cutoff, with a set `H` of reused
gates such that `H.card ≤ 94 u = m / 6` and `lightMass c H ≤ 2 ^ (86 u - 7)` (about
`N ^ 0.15 / 128`, far below the reuse-mass cap of about `N ^ 0.757`), has `S` gates with
`N ^ 13 ≤ S ^ 12`, via `hybrid_budget` with `12 u` rounds. -/
theorem pow_thirteen_hybrid (u : ℕ) (hu : 138 ≤ u)
    (c : Circuit signature (2 ^ (564 * u)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (564 * u))))
    (H : Finset (Fin c.size)) (hH : H ⊆ reusedGates c)
    (hh : H.card ≤ 94 * u) (hl : lightMass c H ≤ 2 ^ (86 * u - 7)) :
    (2 ^ (564 * u) : ℕ) ^ 13 ≤ c.size ^ 12 := by
  exact Hybrid.pow_thirteen_of_hybrid_budget u c.size _ _ hu hh hl
    (hybrid_budget (by omega) (12 * u) (by omega) c hc H hH)

/-- The same, as an infinitely-often statement in `m`. -/
theorem frequently_pow_thirteen_hybrid :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M m)) →
        ∀ H ⊆ reusedGates c, 6 * H.card ≤ m →
          128 * lightMass c H ≤ 2 ^ (86 * (m / 564)) →
            (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  apply frequently_atTop.2
  intro n
  let u := max 138 n
  have hu : 138 ≤ u := le_max_left _ _
  have hn : n ≤ u := le_max_right _ _
  refine ⟨564 * u, by omega, fun c hc H hH hh hl =>
    pow_thirteen_hybrid u hu c hc H hH (by omega) ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
  have he : 128 * 2 ^ (86 * u - 7) = 2 ^ (86 * u) := by
    change 2 ^ 7 * 2 ^ _ = _
    rw [← pow_add]; congr 1; omega
  rw [he]
  simpa using hl

/-- With no heavy gates the light mass is the reuse mass: reused gates plus their reads. -/
theorem lightMass_empty {n : ℕ} (c : Circuit signature n 1) :
    lightMass c ∅ = (reusedGates c).card + reusedFanOut c := by
  simp [lightMass, reusedFanOut, Finset.sum_add_distrib]

/-- With no heavy gates the light cap is exactly the reuse-mass cap: `H.card = 0` forces
`H = ∅`, and `lightMass c ∅` is the reuse mass. Not formalized here: `hybrid_budget` at `H = ∅`,
divided by `2 ^ (48 r)`, is the reuse-mass shrinkage bound of `ReuseMass.lean`, and with
`k = 2 ^ (300 u - 7)` at `m = 396 u` and `3 u` rounds it gives `pow_thirteen_le_of_reuseMass`. -/
theorem reuseMass_le_iff_no_heavy {n : ℕ} (c : Circuit signature n 1) (k : ℕ) :
    (reusedGates c).card + reusedFanOut c ≤ k ↔
      ∃ H ⊆ reusedGates c, H.card = 0 ∧ lightMass c H ≤ k := by
  constructor
  · intro h
    exact ⟨∅, Finset.empty_subset _, rfl, by rwa [lightMass_empty]⟩
  · rintro ⟨H, _, he, hl⟩
    rwa [Finset.card_eq_zero.mp he, lightMass_empty] at hl

/-- With no light mass the heavy cap is exactly the guess-and-check cap. The exponents at those
caps are proved in `MoreReuse.lean`: `m / 3` gives `100 / 99`
(`PNP.MoreReuse.pow_hundred_le_of_reusedGates_third`) and `26 m / 99` gives `13 / 12`
(`PNP.MoreReuse.pow_thirteen_le_of_reusedGates`). Checked by hand, not in Lean: `hybrid_budget`
with `H = R` at `m = 99 t` and `3 t` rounds also gives them for large `t`. -/
theorem reusedGates_le_iff_no_light {n : ℕ} (c : Circuit signature n 1) (k : ℕ) :
    (reusedGates c).card ≤ k ↔
      ∃ H ⊆ reusedGates c, H.card ≤ k ∧ lightMass c H = 0 := by
  constructor
  · intro h
    exact ⟨reusedGates c, Finset.Subset.rfl, h, by simp [lightMass]⟩
  · rintro ⟨H, _, hh, hl⟩
    apply (Finset.card_le_card _).trans hh
    intro g hg
    by_contra hn
    have hz := Finset.sum_eq_zero_iff.mp hl g (Finset.mem_sdiff.mpr ⟨hg, hn⟩)
    omega

/-- The hybrid caps can be met by the circuit of a formula, guessing no gates. -/
theorem exists_circuit_meets_hybrid_caps (u : ℕ) (hu : 138 ≤ u) :
    ∃ c : Circuit signature (2 ^ (564 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (564 * u))) ∧
        ∃ H ⊆ reusedGates c, H.card ≤ 94 * u ∧ lightMass c H ≤ 2 ^ (86 * u - 7) := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (PNP.MoreReuse.M (564 * u))
  refine ⟨F.toCircuit, hF.toCircuit, ∅, Finset.empty_subset _, ?_,
    by simp [lightMass, reusedGates_toCircuit]⟩
  rw [Finset.card_empty]
  exact (Nat.mul_pos (by decide) (show 0 < u from lt_of_lt_of_le (by decide) hu)).le

/-- **Beyond both earlier caps.** Write `m = 564 u`. Pad a formula with `m ^ 2 - 1` double reads,
ending at `z`. Append `2 ^ m` AND gates, first `z ∧ z`, then the previous result AND `z`. Guess
just `z`. The circuit has more than `m / 3` reused gates, so it fails both caps of
`MoreReuse.lean` as written, and its reuse mass (at least `readCount z = 2 ^ m + 1`) is above the
cap of `frequently_pow_thirteen_le_of_reuseMass` at this arity, yet it meets the hybrid caps
with `H = {z}`. For `u` a multiple of 33 (so `u ≥ 165`), `564 u` is also of the forms `396 u'`
and `99 t` at which the earlier bounds are stated; the `MoreReuse` bounds hold only infinitely
often, so they assert nothing at a given arity. -/
theorem exists_circuit_beyond_both_caps (u : ℕ) (hu : 138 ≤ u) :
    ∃ c : Circuit signature (2 ^ (564 * u)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (564 * u))) ∧
        (reusedGates c).card = (564 * u) ^ 2 ∧
        564 * u < 3 * (reusedGates c).card ∧
        2 ^ (300 * (564 * u / 396) - 7) < (reusedGates c).card + reusedFanOut c ∧
        ∃ z ∈ reusedGates c, readCount c (.gate z) = 2 ^ (564 * u) + 1 ∧
          lightMass c {z} + 3 = 3 * (564 * u) ^ 2 ∧
          lightMass c {z} ≤ 2 ^ (86 * u - 7) := by
  obtain ⟨c, hc, hcard, z, hz, hreads, hother⟩ :=
    Hybrid.exists_chain_circuit (PNP.MoreReuse.M (564 * u)) ((564 * u) ^ 2 - 1) (2 ^ (564 * u)) 0
      (by positivity)
  have hsq : 564 * u ≤ (564 * u) ^ 2 := Nat.le_self_pow (by decide) _
  have hcount : (reusedGates c).card = (564 * u) ^ 2 := by omega
  have hmass : lightMass c {z} + 3 = 3 * (564 * u) ^ 2 := by
    rw [lightMass, Finset.sdiff_singleton_eq_erase]
    have heq : ∀ g ∈ (reusedGates c).erase z, 1 + readCount c (.gate g) = 3 := by
      intro g hg
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hg
      rw [hother g hmem hne]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
    have := Finset.card_erase_add_one hz
    omega
  refine ⟨c, hc, hcount, by omega, ?_, z, hz, hreads, hmass, ?_⟩
  · have hfan : readCount c (.gate z) ≤ reusedFanOut c :=
      Finset.single_le_sum (f := fun g => readCount c (.gate g)) (fun _ _ => Nat.zero_le _) hz
    have : (2 : ℕ) ^ (300 * (564 * u / 396) - 7) ≤ 2 ^ (564 * u) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · calc
      _ ≤ 3 * (564 * u) ^ 2 := by omega
      _ = (3 * 564 ^ 2) * u ^ 2 := by ring
      _ ≤ 2 ^ 20 * (2 ^ u) ^ 2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2)
      _ = 2 ^ (20 + u * 2) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end PNP.ReuseMass
