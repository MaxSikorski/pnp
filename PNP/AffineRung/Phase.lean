/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Two

/-! # Recovering the phase from two settings of the last bit -/

namespace PNP.AffineRung

open Cslib Cslib.BitString Cslib.Circuits.Boolean Finset

local notation "K" => AlgebraicClosure (ZMod 2)

-- At residue one both gates return one. Their weighted sum must be ω.
private theorem cube_root_eq {ω : K} (hω : IsPrimitiveRoot ω 3) : ω = ω ^ 2 + 1 := by
  have h : ω + (ω ^ 2 + 1) = 0 := by
    simpa [sum_range_succ, add_assoc, add_comm, add_left_comm] using
      hω.geom_sum_eq_zero (by decide)
  exact (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)

private theorem phase_eq {n : ℕ} {ω : K} (hω : IsPrimitiveRoot ω 3) (x : BitString n) :
    ω ^ weight x = ω ^ 2 * bitVal K (modGate 3 (n + 1) (Fin.snoc x false)) +
      bitVal K (modGate 3 (n + 1) (Fin.snoc x true)) := by
  have hgate (b : Bool) : modGate 3 (n + 1) (Fin.snoc x b) =
      decide ((weight x + b.toNat) % 3 ≠ 0) := by
    rw [← weight_snoc]
    rfl
  have hpow : ω ^ weight x = ω ^ (weight x % 3) := by
    conv_lhs => rw [← Nat.div_add_mod (weight x) 3]
    rw [pow_add, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hw : weight x % 3 = 0 ∨ weight x % 3 = 1 ∨ weight x % 3 = 2 := by omega
  rw [hpow, hgate, hgate]
  rcases hw with hw | hw | hw
  · simp [bitVal, Nat.add_mod (weight x) 1, hw]
  · simpa [bitVal, Nat.add_mod (weight x) 1, hw] using cube_root_eq hω
  · simp [bitVal, Nat.add_mod (weight x) 1, hw]

open scoped Classical in
/-- Interpolating the two approximations can cost at most the sum of their errors. -/
public theorem approx_phase_aux {n ℓ s : ℕ} {ω : K} (hω : IsPrimitiveRoot ω 3)
    (h : ∀ b : Bool, ∃ A ∈ lowDegree K (Fin n) ℓ,
      (univ.filter fun x => A x ≠ bitVal K (modGate 3 (n + 1) (Fin.snoc x b))).card *
        2 ^ ℓ ≤ s * 2 ^ n) :
    ∃ A ∈ lowDegree K (Fin n) ℓ,
      (univ.filter fun x => A x ≠ ω ^ weight x).card * 2 ^ ℓ ≤ 2 * s * 2 ^ n := by
  choose A hA herr using h
  let E (b : Bool) := univ.filter fun x => A b x ≠ bitVal K (modGate 3 (n + 1) (Fin.snoc x b))
  refine ⟨ω ^ 2 • A false + A true,
    Submodule.add_mem _ (Submodule.smul_mem _ _ (hA false)) (hA true), ?_⟩
  have hsub : (univ.filter fun x => (ω ^ 2 • A false + A true) x ≠ ω ^ weight x) ⊆
      E false ∪ E true := by
    intro x hx
    by_contra hbad
    simp only [E, mem_union, mem_filter, mem_univ, true_and, not_or, ne_eq, not_not] at hbad
    apply (mem_filter.mp hx).2
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbad.1, hbad.2, phase_eq hω]
  calc
    _ ≤ ((E false).card + (E true).card) * 2 ^ ℓ :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
    _ ≤ s * 2 ^ n + s * 2 ^ n := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (herr false) (herr true)
    _ = 2 * s * 2 ^ n := by rw [two_mul, Nat.add_mul]

end PNP.AffineRung
