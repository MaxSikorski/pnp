/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.GridRung
import Mathlib.GroupTheory.Perm.Fin

/-!
# Expanding the Hamiltonian cycle polynomial

An order starting at vertex zero amounts to a permutation of the remaining vertices.
Each such order contributes a single product of entries of the generic matrix.
-/

namespace PNP.AffineRung

open Equiv Cslib.Circuits.Arithmetic PNP.GridRung

private theorem sum_orders {k : ℕ} {R : Type} [AddCommMonoid R]
    (F : Perm (Fin (k + 1)) → R) :
    ∑ π : Perm (Fin (k + 1)) with π 0 = 0, F π =
      ∑ σ : Perm (Fin k), F (Perm.decomposeFin.symm (0, σ)) := by
  rw [Finset.sum_filter, ← Equiv.sum_comp Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp

/-- The cycle sum itself supplies a witness with one product for each cyclic order. -/
public theorem hc_meets_hypotheses_aux (m : ℕ) (hm : 1 ≤ m) :
    AgreesOnZeroOne ((hcFamily (ZMod 2)).poly m) ((hcFamily (ZMod 2)).poly m) ∧
      ∃ k ≤ Nat.factorial (m - 1), ∃ d : Fin k → ℕ,
        ∃ f : ∀ j, Fin (d j) → MvPolynomial (Fin (m * m)) (ZMod 2),
          (∀ j i, (f j i).totalDegree ≤ 1) ∧
            (hcFamily (ZMod 2)).poly m = ∑ j, ∏ i, f j i := by
  refine ⟨fun _ _ => rfl, ?_⟩
  obtain _ | n := m
  · omega
  let e := (Fintype.equivFin (Perm (Fin n))).symm
  let π j := Perm.decomposeFin.symm (0, e j)
  let M := genericMatrix (ZMod 2) (n + 1)
  refine ⟨Fintype.card (Perm (Fin n)), by simp [Fintype.card_perm], fun _ => n + 1,
    fun j i => M (π j i) (π j (finRotate _ i)), ?_, ?_⟩
  · intro j i
    simp [M, genericMatrix]
  · change M.hamiltonianCycleSum = _
    rw [Matrix.hamiltonianCycleSum_eq_sum_orders, sum_orders, ← Equiv.sum_comp e]

end PNP.AffineRung
