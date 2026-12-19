/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
public import CslibFrontier.Computability.MCSP.FormulaLowerBound
import PNP.MoreReuse.LineReads
import PNP.MoreReuseEventually.Block

/-!
# More reuse at every large arity

We follow the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?). Guess and check (`LimitedReuse.lean`) turns a De Morgan circuit (`S` gates, `b` reused)
deciding the cubic MCSP slice `M m` on `N = 2 ^ m` bits into a formula. `MoreReuse.lean` compares
it with cslib-frontier's finite formula bound at `m = 99 t`, giving bounds for infinitely many `m`.

We sharpen the constants by keeping the remainder `j < 129` in `m = 129 t + j` and the saving
`19 ^ 4 < 2 ^ 17` per four restriction rounds. For `t ≥ 102`, `4 t` rounds give
`2 ^ (m + 47 t) ≤ 2 L` for the formula size `L`. Under either cap, guess and check gives
`2 ^ (m + 47 t - b - 2) ≤ S`.

* At every `m ≥ 13158`, `b ≤ 7 m / 20` gives `N ^ 100 ≤ S ^ 99`
  (`pow_hundred_le_of_reusedGates_seven_twentieths`).
* At every `m ≥ 60000`, `b ≤ 7 m / 25` gives `N ^ 13 ≤ S ^ 12`
  (`pow_thirteen_le_of_reusedGates_eventually`).

The earlier bounds for `m / 3` and `26 m / 99` at infinitely many arities follow
(`reusedGates_third_of_seven_twentieths`, `reusedGates_twentySix_of_eventually`). A formula's
circuit reuses no gate (`reusedGates_toCircuit`), so both caps can be met at every arity.
For every `u ≥ 1`, padding gives `7 u` reused gates at `m = 20 u`. This meets the `7 m / 20` cap
and breaks the one-third cap (`exists_circuit_beyond_third_cap`) and the `7 m / 25` cap. The same
padding with `7 u` gates at `m = 25 u` (`exists_double_chain`) meets the `7 m / 25` cap and breaks
the `26 m / 99` cap. These circuits contain a formula for the same function, so they give no new
lower bound.

The argument is ours (2026-12-18), the one in `MoreReuse.lean` with the remainder kept.
We checked the paper argument by hand before writing the Lean statement. We know of no published
statement of it, but we have not checked priority. A circuit with `b` reused gates is a formula
with `b` nondeterministic bits in the sense of Klauck (2007, *One-way communication complexity
and the Nečiporuk lower bound on formula size*, SIAM J. Comput.). There is no new idea about
reuse. With cslib-frontier's formula bound as the base, the bound stops being superlinear at
about `47 t` reused gates, about `0.36 m`.

Locality check, by hand: the statements and the argument (guess and check, then formula
shrinkage) are about De Morgan circuits. The oracle circuits behind
`PNP.Locality.not_MCSPHardLocal` are not De Morgan circuits, so they do not refute them.

NOT proved here are the `m ^ 2` target (the same `N ^ (13 / 12)` bound for circuits with up to
`m ^ 2` reused gates and no limit on how often each is read), any bound past about `0.36 m` reused
gates by this argument, `MCSPHard`, any lower bound for unrestricted circuits, or anything about
whether P equals NP.
-/

@[expose] public section

namespace PNP.MoreReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.LimitedReuse

-- For `t ≥ 102` and every `m < 129 (t + 1)`, the description cost plus eight is at most two
-- thirds of `2 ^ t`.
private theorem description_le_two_pow {m t : ℕ} (ht : 102 ≤ t) (hm : m < 129 * (t + 1)) :
    3 * (computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) + 8) ≤ 2 ^ (t + 1) := by
  exact description_le_two_pow_block ht hm

-- Keep the remainder to bound the formula size at every arity in block `t ≥ 102`.
private theorem two_pow_le_formulaSize_of_block {m t : ℕ} (ht : 102 ≤ t) (lo : 129 * t ≤ m)
    (hi : m < 129 * (t + 1)) : 2 ^ (m + 47 * t) ≤ 2 * formulaSize (M m) := by
  exact formulaSize_lower_of_block ht lo hi

-- Guess and check gives `2 ^ e ≤ S` whenever `b + e + 2 ≤ m + 47 t`.
private theorem two_pow_le_size_of_block {m t e : ℕ} (ht : 102 ≤ t) (lo : 129 * t ≤ m)
    (hi : m < 129 * (t + 1)) {c : Circuit signature (2 ^ m) 1}
    (hc : c.Computes interpretation (single (M m)))
    (he : (reusedGates c).card + e + 2 ≤ m + 47 * t) : 2 ^ e ≤ c.size := by
  exact size_lower_of_formulaSize hc
    (two_pow_le_formulaSize_of_block ht lo hi) he

-- At every `m ≥ 13158 = 129 * 102`, `20 b ≤ 7 m` gives `N ^ 100 ≤ S ^ 99`.
private theorem pow_hundred_le_of_ge {m : ℕ} (hm : 13158 ≤ m) {c : Circuit signature (2 ^ m) 1}
    (hc : c.Computes interpretation (single (M m))) (hb : 20 * (reusedGates c).card ≤ 7 * m) :
    (2 ^ m : ℕ) ^ 100 ≤ c.size ^ 99 := by
  let t := m / 129
  let e := m + 47 * t - (reusedGates c).card - 2
  have h : 2 ^ e ≤ c.size :=
    two_pow_le_size_of_block (t := t) (by omega) (by omega) (by omega) hc (by omega)
  apply le_trans _ (Nat.pow_le_pow_left h 99)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

-- At every `m ≥ 60000`, `25 b ≤ 7 m` gives `N ^ 13 ≤ S ^ 12`.
private theorem pow_thirteen_le_of_ge {m : ℕ} (hm : 60000 ≤ m) {c : Circuit signature (2 ^ m) 1}
    (hc : c.Computes interpretation (single (M m))) (hb : 25 * (reusedGates c).card ≤ 7 * m) :
    (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  let t := m / 129
  let e := m + 47 * t - (reusedGates c).card - 2
  have h : 2 ^ e ≤ c.size :=
    two_pow_le_size_of_block (t := t) (by omega) (by omega) (by omega) hc (by omega)
  apply le_trans _ (Nat.pow_le_pow_left h 12)
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **Reuse up to `7 m / 20` at every large arity.** For `m ≥ 13158`, every De Morgan circuit
deciding `M m` with `S` gates, at most `7 m / 20` reused, satisfies `(2 ^ m) ^ 100 ≤ S ^ 99`. -/
theorem pow_hundred_le_of_reusedGates_seven_twentieths :
    ∀ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        20 * (reusedGates c).card ≤ 7 * m →
          (2 ^ m : ℕ) ^ 100 ≤ c.size ^ 99 := by
  filter_upwards [eventually_ge_atTop 13158] with m hm c hc hb
  exact pow_hundred_le_of_ge hm hc hb

/-- **The 13/12 exponent at every large arity.** For `m ≥ 60000`, every De Morgan circuit deciding
`M m` with `S` gates, at most `7 m / 25` reused, satisfies `(2 ^ m) ^ 13 ≤ S ^ 12`. -/
theorem pow_thirteen_le_of_reusedGates_eventually :
    ∀ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        25 * (reusedGates c).card ≤ 7 * m →
          (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  filter_upwards [eventually_ge_atTop 60000] with m hm c hc hb
  exact pow_thirteen_le_of_ge hm hc hb

/-- The one-third statement of `pow_hundred_le_of_reusedGates_third`, recovered from
`pow_hundred_le_of_reusedGates_seven_twentieths`. -/
theorem reusedGates_third_of_seven_twentieths :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        3 * (reusedGates c).card ≤ m →
          (2 ^ m : ℕ) ^ 100 ≤ c.size ^ 99 := by
  apply Eventually.frequently
  filter_upwards [pow_hundred_le_of_reusedGates_seven_twentieths] with m h c hc hb
  exact h c hc (by omega)

/-- The `26 m / 99` statement of `pow_thirteen_le_of_reusedGates`, recovered from
`pow_thirteen_le_of_reusedGates_eventually`. -/
theorem reusedGates_twentySix_of_eventually :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        99 * (reusedGates c).card ≤ 26 * m →
          (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  apply Eventually.frequently
  filter_upwards [pow_thirteen_le_of_reusedGates_eventually] with m h c hc hb
  exact h c hc (by omega)

/-- For `u ≥ 1` we pad a formula for `M (20 u)` with two NOT gates and `7 u` AND gates. Each AND
reads the previous output twice. Exactly `7 u` gates are reused, meeting the `7 m / 20` cap at
`m = 20 u` with equality and breaking the one-third cap (`3 · 7 u > 20 u`). The circuit contains
the original formula, so it gives no new lower bound. -/
theorem exists_circuit_beyond_third_cap (u : ℕ) (_hu : 1 ≤ u) :
    ∃ c : Circuit signature (2 ^ (20 * u)) 1,
      c.Computes interpretation (single (M (20 * u))) ∧ (reusedGates c).card = 7 * u := by
  obtain ⟨c, hc, hcard, _⟩ := exists_double_chain (M (20 * u)) (7 * u)
  exact ⟨c, hc, hcard⟩

end PNP.MoreReuse
