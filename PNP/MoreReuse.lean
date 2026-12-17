/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse
import PNP.MoreReuse.LineReads

/-!
# More reuse at the cubic MCSP cutoff

We follow the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse
a gate?). A circuit may compute a value once and read it many times. A formula may not.
`LimitedReuse.lean` converts a circuit with `S` gates, `b` of them reused, into a formula with at
most `2 ^ b * (2 * S + 1)` leaves (guess and check). With cslib-frontier's `Ω(N ^ (4/3))` formula
bound for MCSP at the cubic cutoff, it gets `Ω(N ^ (7/6))` gates when `b ≤ m / 6`, for `N = 2 ^ m`.

The formula bound comes from a finite theorem with a factor `19 / 2 ^ 48` per restriction round,
which the published corollary rounds to `32 / 2 ^ 48`. Keeping `19` (with `m = 99 t` and `3 t`
rounds) stretches guess and check to `b ≤ m / 3` with a bound `N ^ 100 ≤ S ^ 99`
(`pow_hundred_le_of_reusedGates_third`), and gives the `13 / 12` exponent up to
`b ≤ 26 m / 99` (`pow_thirteen_le_of_reusedGates`). Both hold for infinitely many `m`, not
necessarily all. The cap can be met (`exists_circuit_meets_third_cap`).

With these constants, guess and check stays superlinear up to about `35 m / 99` reused gates.
Then `2 ^ b` swallows the formula bound. The `m ^ 2` target (the same `N ^ (13 / 12)` bound for
circuits with up to `m ^ 2` reused gates and no limit on how often each is read) needs a lemma to
beat `2 ^ b`. Oracle circuits in `PNP.Locality.not_MCSPHardLocal` reuse far more than `m ^ 2` gates
so they do not refute it. NOT proved: the target, `MCSPHard`, or anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.MoreReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.LimitedReuse

/-- The `2 ^ m`-bit slice of MCSP at the same cubic cutoff used in `PNP.LimitedReuse`. -/
noncomputable def M (m : ℕ) : BooleanFunction (2 ^ m) :=
  (Cslib.GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m)

private theorem eventually_description_le :
    ∀ᶠ t : ℕ in atTop, 2 * (computableFunctionsLogBound (99 * t)
      (polynomialRestrictionCutoff 16 (99 * t)) + 8) ≤ 2 ^ (3 * t) := by
  let s t := polynomialRestrictionCutoff 16 (99 * t)
  have hpoly : PolynomiallyBounded fun t =>
      2 * ((s t + 1) * (2 * (99 * t + s t + 1) + 3) + 8) := by
    dsimp [s, polynomialRestrictionCutoff]
    fun_prop
  obtain ⟨d, hd⟩ := hpoly
  have hexp := Asymptotics.isLittleO_iff_nat_mul_le.mp
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (show (1 : ℝ) < 2 by norm_num)) 1
  filter_upwards [hd, hexp] with t hpoly hexp
  calc
    _ ≤ 2 * ((s t + 1) * (2 * (99 * t + s t + 1) + 3) + 8) := by
      gcongr
      exact computableFunctionsLogBound_le_poly _ _
    _ ≤ t ^ d := hpoly
    _ ≤ 2 ^ t := by exact_mod_cast (by simpa using hexp : (t : ℝ) ^ d ≤ 2 ^ t)
    _ ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem eventually_formulaSize_lower :
    ∀ᶠ t : ℕ in atTop, 2 ^ (134 * t) ≤ 2 * formulaSize (M (99 * t)) := by
  filter_upwards [eventually_description_le, eventually_ge_atTop (1 : ℕ)] with t hdesc ht
  let s := polynomialRestrictionCutoff 16
  let L := formulaSize (M (99 * t))
  let D := computableFunctionsLogBound (99 * t) (s (99 * t))
  have hcut := formulaSize_slice_lower_bound s (m := 99 * t) (k := 16) (by decide)
    (by omega) (3 * t) (by dsimp [s, polynomialRestrictionCutoff]; gcongr; omega)
  change (2 : ℚ≥0) ^ (99 * t) * ((2 ^ 32)⁻¹) ^ (3 * t) ≤
    (19 / 2 ^ 48) ^ (3 * t) * L + D + 8 at hcut
  rw [inv_pow, ← pow_mul, show 99 * t = 3 * t + 32 * (3 * t) by omega,
    pow_add, mul_inv_cancel_right₀ (by positivity)] at hcut
  -- Three rounds cost at most 2⁻¹³¹ since 19³ ≤ 2¹³ and the denominator is 2¹⁴⁴.
  have hshrink : (19 / (2 : ℚ≥0) ^ 48) ^ (3 * t) ≤ (2 ^ (131 * t))⁻¹ := by
    rw [pow_mul, pow_mul, ← inv_pow]
    gcongr
    rw [div_pow, inv_eq_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    norm_num
  have hD : (D : ℚ≥0) + 8 ≤ 2 ^ (3 * t) / 2 := by
    apply (le_div_iff₀ (by decide : (0 : ℚ≥0) < 2)).2
    rw [mul_comm]
    exact_mod_cast hdesc
  have hhalf : (2 : ℚ≥0) ^ (3 * t) / 2 ≤ (2 ^ (131 * t))⁻¹ * L := by
    apply (add_le_add_iff_right ((2 : ℚ≥0) ^ (3 * t) / 2)).mp
    calc
      _ = (2 : ℚ≥0) ^ (3 * t) := by ring
      _ ≤ (19 / 2 ^ 48) ^ (3 * t) * L + (D + 8) := by simpa only [add_assoc] using hcut
      _ ≤ _ := by gcongr
  have hfinal : (2 : ℚ≥0) ^ (134 * t) ≤ 2 * L := calc
    (2 : ℚ≥0) ^ (134 * t) = (2 ^ (3 * t) / 2) * 2 ^ (131 * t) * 2 := by
      rw [show 134 * t = 3 * t + 131 * t by omega, pow_add]
      ring
    _ ≤ (((2 : ℚ≥0) ^ (131 * t))⁻¹ * L) * 2 ^ (131 * t) * 2 := by gcongr
    _ = 2 * (L : ℚ≥0) := by field_simp
  exact_mod_cast hfinal

private theorem pow_le_size_of_reuse_budget {t e : ℕ} {c : Circuit signature (2 ^ (99 * t)) 1}
    (hc : c.Computes interpretation (single (M (99 * t))))
    (hL : 2 ^ (134 * t) ≤ 2 * formulaSize (M (99 * t)))
    (he : (reusedGates c).card + e + 2 ≤ 134 * t) : 2 ^ e ≤ c.size := by
  by_contra! hs
  have hsmall : 2 * c.size + 1 < 2 ^ (e + 1) := by rw [pow_succ]; omega
  have hlt : 2 * formulaSize (M (99 * t)) < 2 ^ (134 * t) := calc
    _ ≤ 2 * (2 ^ (reusedGates c).card * (2 * c.size + 1)) := by
      gcongr
      exact formulaSize_le_of_reusedGates hc
    _ < 2 * (2 ^ (reusedGates c).card * 2 ^ (e + 1)) := by gcongr
    _ = 2 ^ ((reusedGates c).card + e + 2) := by
      rw [← pow_add, mul_comm, ← pow_succ]
      congr 1
    _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  exact (not_lt_of_ge hL) hlt

/-- **Reuse up to a third.** For infinitely many `m`, every De Morgan circuit deciding `M m`
in which at most `m / 3` gates are reused has `S` gates with `(2 ^ m) ^ 100 ≤ S ^ 99`. -/
theorem pow_hundred_le_of_reusedGates_third :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        3 * (reusedGates c).card ≤ m →
          (2 ^ m : ℕ) ^ 100 ≤ c.size ^ 99 := by
  apply frequently_atTop.2
  intro n
  obtain ⟨t, hL, ht, hn⟩ := (eventually_formulaSize_lower.and
    ((eventually_ge_atTop (2 : ℕ)).and (eventually_ge_atTop n))).exists
  refine ⟨99 * t, by omega, fun c hc hb => ?_⟩
  have hs : 2 ^ (100 * t) ≤ c.size := pow_le_size_of_reuse_budget hc hL (by omega)
  calc
    _ = (2 ^ (100 * t) : ℕ) ^ 99 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ _ := Nat.pow_le_pow_left hs 99

/-- **The 13/12 exponent.** For infinitely many `m`, every De Morgan circuit deciding `M m` in which
at most `26 * m / 99` gates are reused has `S` gates with `(2 ^ m) ^ 13 ≤ S ^ 12`. -/
theorem pow_thirteen_le_of_reusedGates :
    ∃ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) →
        99 * (reusedGates c).card ≤ 26 * m →
          (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  apply frequently_atTop.2
  intro n
  obtain ⟨t, hL, ht, hn⟩ := (eventually_formulaSize_lower.and
    ((eventually_ge_atTop (3 : ℕ)).and (eventually_ge_atTop n))).exists
  refine ⟨99 * t, by omega, fun c hc hb => ?_⟩
  have hs : 2 ^ (108 * t - 2) ≤ c.size := pow_le_size_of_reuse_budget hc hL (by omega)
  calc
    _ ≤ (2 ^ (108 * t - 2) : ℕ) ^ 12 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hs 12

/-- For every `m`, the circuit of a formula for `M m` meets the one-third cap because it reuses
no gate. -/
theorem exists_circuit_meets_third_cap (m : ℕ) :
    ∃ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single (M m)) ∧ 3 * (reusedGates c).card ≤ m := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (M m)
  exact ⟨F.toCircuit, hF.toCircuit, by simp [reusedGates_toCircuit]⟩

/-- The new range is not empty: for every `t ≥ 1` some circuit deciding `M (99 * t)` has exactly
`26 * t` reused gates, more than the earlier `m / 6` cap, and within both new caps (a formula's
circuit followed by two NOT gates and `26 * t` gates `z ∧ z`; each AND reads its predecessor
twice). -/
theorem exists_circuit_reusedGates_eq (t : ℕ) (_ht : 1 ≤ t) :
    ∃ c : Circuit signature (2 ^ (99 * t)) 1,
      c.Computes interpretation (single (M (99 * t))) ∧ (reusedGates c).card = 26 * t := by
  obtain ⟨c, hc, hcard, _⟩ := exists_double_chain (M (99 * t)) (26 * t)
  exact ⟨c, hc, hcard⟩

end PNP.MoreReuse
