/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.HamiltonianCycle
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycleSplit

/-!
# Padding a ring by splitting vertices

A split adds one vertex and uses only old entries, zero and one. After all the splits,
renumber the vertices and read the matrix in the variable order of the generic matrix.
-/

namespace PNP.AffineRung

open MvPolynomial Cslib.Circuits.Arithmetic

private theorem split_affine {n : ℕ} {α : Type} [DecidableEq α] (a : α)
    (M : Matrix α α (MvPolynomial (Fin n) (ZMod 2)))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) :
    ∀ i j, (M.splitVertex a i j).totalDegree ≤ 1 := by
  rintro (_ | i) (_ | j) <;> simp only [Matrix.splitVertex]
  all_goals try split_ifs
  all_goals simp [hM]

private theorem pad_affine {n m : ℕ} {α : Type} [Fintype α] [DecidableEq α] (a : α)
    (M : Matrix α α (MvPolynomial (Fin n) (ZMod 2)))
    (hM : ∀ i j, (M i j).totalDegree ≤ 1) (hm : Fintype.card α ≤ m) :
    ∃ g : Fin (m * m) → MvPolynomial (Fin n) (ZMod 2),
      (∀ i, (g i).totalDegree ≤ 1) ∧
      aeval g ((hcFamily (ZMod 2)).poly m) = M.hamiltonianCycleSum := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction t generalizing α with
  | zero =>
    let e : Fin m ≃ α := Fintype.equivOfCardEq (by simp [ht])
    let N := M.submatrix e e
    let g := fun k : Fin (m * m) => N (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    have hN : (genericMatrix (ZMod 2) m).map (aeval g) = N := by
      ext i j : 1
      simp only [Matrix.map_apply, genericMatrix, Matrix.of_apply, aeval_X, g,
        Equiv.symm_apply_apply]
    refine ⟨g, fun i => hM _ _, ?_⟩
    change aeval g (genericMatrix (ZMod 2) m).hamiltonianCycleSum = _
    rw [AlgHom.map_hamiltonianCycleSum, hN]
    exact Matrix.hamiltonianCycleSum_submatrix_equiv e M
  | succ t ih =>
    rw [← M.hamiltonianCycleSum_splitVertex a]
    apply ih none (M.splitVertex a) (split_affine a M hM)
    rw [Fintype.card_option]
    omega

/-- `pad_ringMatrix` with `ringMatrix` unfolded: for `n ≥ 1` and every `m ≥ 3 * n`, an affine
substitution turns `HC_m` into the cycle sum of the three-lane ring with `n` layers. -/
public theorem pad_ringMatrix_aux {n m : ℕ} (hn : 1 ≤ n) (hm : 3 * n ≤ m) :
    ∃ g : Fin (m * m) → MvPolynomial (Fin n) (ZMod 2),
      (∀ i, (g i).totalDegree ≤ 1) ∧
      aeval g ((hcFamily (ZMod 2)).poly m) =
        (Matrix.of fun u v : Fin n × ZMod 3 =>
          if v.1 = finRotate n u.1 then
            if v.2 = u.2 then 1 + X u.1 else if v.2 = u.2 + 1 then X u.1 else 0
          else 0).hamiltonianCycleSum := by
  apply pad_affine (⟨0, hn⟩, 0)
  · intro i j
    simp only [Matrix.of_apply]
    split_ifs
    · exact (totalDegree_add _ _).trans (by simp)
    all_goals simp
  · simpa [ZMod.card, Nat.mul_comm] using hm

end PNP.AffineRung
