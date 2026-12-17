/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycle
public import Mathlib.Algebra.MvPolynomial.Eval
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Data.ZMod.Basic

/-!
# The permutation on the three-lane ring

Each input leaves just one edge out of each vertex. A lap translates the three lanes by the
weight of the input. A nonzero translation visits all lanes, and the partial laps then reach
every layer.
-/

namespace PNP.AffineRung

open Equiv MvPolynomial Cslib Cslib.BitString Cslib.Circuits.Boolean

variable {n : ℕ}

-- First handle the cycle test independently of how the lap shift is calculated.
private theorem cycle_iff_shift_ne_zero [NeZero n] (T : Perm (Fin n × ZMod 3)) (w : ZMod 3)
    (lap : ∀ j, (T ^ n) (0, j) = (0, j + w))
    (path : ∀ i : Fin n, ∃ a, ∀ j, (T ^ i.val) (0, j) = (i, j + a)) :
    T.IsCycleOn Set.univ ↔ w ≠ 0 := by
  constructor
  · intro hc hw
    have h : T.IsCycleOn (Finset.univ : Finset (Fin n × ZMod 3)) := by simpa using hc
    have hfix : (T ^ n) (0, 0) = (0, 0) := by simp [lap, hw]
    have hn := NeZero.pos n
    have hle := Nat.le_of_dvd hn ((h.pow_apply_eq (Finset.mem_univ _)).mp hfix)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card] at hle
    omega
  · intro hw
    have lane (j : ZMod 3) : T.SameCycle (0, 0) (0, j) := by
      have step (a : ZMod 3) : T.SameCycle (0, a) (0, a + w) := by
        rw [← lap]
        exact Perm.SameCycle.rfl.pow_right
      have cases3 : ∀ a b : ZMod 3, a ≠ 0 → b = 0 ∨ b = a ∨ b = a + a := by decide
      have first : T.SameCycle (0, 0) (0, w) := by simpa using step 0
      rcases cases3 w j hw with rfl | rfl | rfl
      · exact .rfl
      · exact first
      · exact first.trans (step w)
    have reach (v : Fin n × ZMod 3) : T.SameCycle (0, 0) v := by
      obtain ⟨i, j⟩ := v
      obtain ⟨a, ha⟩ := path i
      have e := ha (j - a)
      rw [sub_add_cancel] at e
      rw [← e]
      exact (lane _).pow_right
    exact ⟨Set.bijOn_univ.mpr T.bijective, fun u _ v _ => (reach u).symm.trans (reach v)⟩

private def move (x : BitString n) : Perm (Fin n × ZMod 3) where
  toFun u := (finRotate n u.1, u.2 + (x u.1).toNat)
  invFun v := ((finRotate n).symm v.1, v.2 - (x ((finRotate n).symm v.1)).toNat)
  left_inv u := by simp only [Equiv.symm_apply_apply, add_sub_cancel_right, Prod.mk.eta]
  right_inv v := by simp only [Equiv.apply_symm_apply, sub_add_cancel, Prod.mk.eta]

open scoped Fin.NatCast

private theorem move_pow [NeZero n] (x : BitString n) (k : ℕ) (j : ZMod 3) :
    (move x ^ k) (0, j) = (↑k, j + ∑ i ∈ Finset.range k, ((x (↑i : Fin n)).toNat : ZMod 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, Finset.sum_range_succ, ← add_assoc, Nat.cast_succ]
    exact Prod.ext (finRotate_apply _) rfl

private theorem move_isCycleOn [NeZero n] (x : BitString n) :
    (move x).IsCycleOn Set.univ ↔ weight x % 3 ≠ 0 := by
  rw [ne_eq, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  apply cycle_iff_shift_ne_zero
  · intro j
    rw [move_pow, Fin.natCast_self, ← Fin.sum_univ_eq_sum_range, weight_eq_sum_toNat]
    simp only [Fin.cast_val_eq_self, Nat.cast_sum]
  · intro i
    refine ⟨∑ k ∈ Finset.range i.val, ((x (↑k : Fin n)).toNat : ZMod 3), fun j => ?_⟩
    rw [move_pow, Fin.cast_val_eq_self]

-- A permutation matrix has only one candidate for a nonzero term in the sum.
open scoped Classical in
private theorem cycle_sum {α : Type} [Fintype α] [DecidableEq α] (T : Perm α)
    (M : Matrix α α (ZMod 2)) (h : ∀ u v, M u v = if v = T u then 1 else 0) :
    M.hamiltonianCycleSum = if T.IsCycleOn Set.univ then 1 else 0 := by
  rw [Matrix.hamiltonianCycleSum, Finset.sum_filter,
    Finset.sum_eq_single_of_mem T (Finset.mem_univ _)]
  · simp [h]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ := not_forall.mp (mt Equiv.ext hσ)
    have hz : ∏ u, M u (σ u) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hi])
    simp [hz]

/-- Evaluation on the cube tests whether the weight is nonzero modulo three. -/
public theorem eval_ringMatrix_aux (hn : 1 ≤ n) (x : BitString n) :
    eval (bitVal (ZMod 2) ∘ x)
      (Matrix.of fun u v : Fin n × ZMod 3 =>
        if v.1 = finRotate n u.1 then
          if v.2 = u.2 then 1 + X u.1 else if v.2 = u.2 + 1 then X u.1 else 0
        else 0).hamiltonianCycleSum = bitVal (ZMod 2) (modGate 3 n x) := by
  have : NeZero n := ⟨by omega⟩
  rw [RingHom.map_hamiltonianCycleSum, cycle_sum (move x)]
  · simp only [move_isCycleOn, bitVal, modGate, weight, decide_eq_true_eq]
  · intro u v
    simp only [Matrix.map_apply, Matrix.of_apply, Prod.ext_iff]
    change _ = if v.1 = finRotate n u.1 ∧ v.2 = u.2 + (x u.1).toNat then 1 else 0
    split_ifs <;> cases h : x u.1 <;>
      simp_all [bitVal, show (1 : ZMod 2) + 1 = 0 by decide]

end PNP.AffineRung
