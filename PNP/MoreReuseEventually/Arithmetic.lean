/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.MCSP.FormulaLowerBound

/-!
# The description cost at every large arity

We bound the description cost of cslib-frontier's formula bound at the upper end of each block of
129 arities. Starting at block 102, our bound grows by at most a factor of two per block. This
also bounds the ceiling of the logarithm in the cost.
-/

namespace PNP.MoreReuse

open Cslib.Circuits.Boolean Cslib.MCSP

private def X (m : ℕ) := m + polynomialRestrictionCutoff 16 m + 1

private def F (u : ℕ) := 3 * (X (129 * (103 + u)) * (2 * (94 + u) + 3) + 8)

/-- For `t ≥ 102` and `m < 129 (t + 1)`, the description cost plus eight is at most two thirds of
`2 ^ t`. -/
public theorem description_le_two_pow_block {m t : ℕ} (ht : 102 ≤ t) (hm : m < 129 * (t + 1)) :
    3 * (computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) + 8) ≤ 2 ^ (t + 1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hf : F u ≤ 2 ^ (102 + u + 1) := by
    clear hm ht
    induction u with
    | zero => norm_num [F, X, polynomialRestrictionCutoff]
    | succ u ih =>
      rw [show 102 + u.succ + 1 = 102 + u + 1 + 1 by omega, pow_succ]
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      dsimp [F, X, polynomialRestrictionCutoff]
      ring_nf
      gcongr <;> norm_num
  have hup : m ≤ 129 * (103 + u) := by omega
  have hx : X m ≤ X (129 * (103 + u)) := by
    dsimp [X, polynomialRestrictionCutoff]
    gcongr
  have hl : Nat.clog 2 (X m) ≤ 94 + u := by
    apply (Nat.clog_le_iff_le_pow (by norm_num)).2
    apply hx.trans
    have h := Nat.mul_le_mul_left (X (129 * (103 + u)))
      (show 171 ≤ 2 * (94 + u) + 3 by omega)
    rw [show 102 + u + 1 = 94 + u + 9 by omega, pow_add,
      show (2 : ℕ) ^ 9 = 512 by norm_num] at hf
    unfold F at hf
    omega
  refine le_trans ?_ hf
  change 3 * ((polynomialRestrictionCutoff 16 m + 1) * (2 * Nat.clog 2 (X m) + 3) + 8) ≤ _
  unfold F
  have hs : polynomialRestrictionCutoff 16 m + 1 ≤ X (129 * (103 + u)) :=
    le_trans (by unfold X; omega) hx
  gcongr

end PNP.MoreReuse
