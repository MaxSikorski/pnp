/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Adding approximations on the Boolean cube -/

namespace PNP.AffineRung

open Cslib Cslib.BitString Finset

local notation "K" => AlgebraicClosure (ZMod 2)

open scoped Classical in
/-- `approx_sum` with `Approximable` unfolded: if each of `k ≤ s` functions differs from some
function of degree at most `ℓ` on at most a `1 / 2 ^ ℓ` fraction of the inputs, their sum does
so on at most an `s / 2 ^ ℓ` fraction. -/
public theorem approx_sum_aux {n k ℓ s : ℕ} (hk : k ≤ s) (f : Fin k → BitString n → K)
    (hf : ∀ j, ∃ A ∈ lowDegree K (Fin n) ℓ,
      (univ.filter fun x => A x ≠ f j x).card * 2 ^ ℓ ≤ 1 * 2 ^ n) :
    ∃ A ∈ lowDegree K (Fin n) ℓ,
      (univ.filter fun x => A x ≠ (∑ j, f j) x).card * 2 ^ ℓ ≤ s * 2 ^ n := by
  choose A hA herr using hf
  refine ⟨∑ j, A j, Submodule.sum_mem _ (fun j _ => hA j), ?_⟩
  let E (j : Fin k) := univ.filter fun x => A j x ≠ f j x
  have hsub : (univ.filter fun x => (∑ j, A j) x ≠ (∑ j, f j) x) ⊆ univ.biUnion E := by
    intro x hx
    by_contra h
    apply (mem_filter.mp hx).2
    simp only [Finset.sum_apply]
    refine sum_congr rfl fun j hj => ?_
    exact not_not.mp fun hne => h (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, hne⟩⟩)
  calc
    _ ≤ (∑ j, (E j).card) * 2 ^ ℓ :=
      Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ j, (E j).card * 2 ^ ℓ := sum_mul ..
    _ ≤ ∑ _j : Fin k, 1 * 2 ^ n := sum_le_sum fun j _ => herr j
    _ = k * 2 ^ n := by simp
    _ ≤ s * 2 ^ n := Nat.mul_le_mul_right _ hk

end PNP.AffineRung
