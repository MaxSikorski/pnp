/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Making one more layer constant

We choose the guesses at the zero completion of the prefix. For this fixed prefix, we
bound the chance of a new failure on fresh rounds. The leaf counts we average over the
prefix come from formulas with all guesses false.
-/

namespace PNP.ReuseDepthH

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth PNP.ReuseDepth
open scoped BigOperators

private theorem mean_leaves {m : ℕ} (hm : 32 < m) (R : ℕ) {ι : Type} [Fintype ι]
    (F : ι → Formula signature (2 ^ m)) :
    (𝔼 k : Fin R → Fin (2 ^ 48) → BinaryField m,
      ((∑ g, (F g).leafSizeIn (rounds hm k).free : ℕ) : ℚ≥0)) =
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ R * (∑ g, (F g).leafSize : ℕ) := by
  let w (a : Fin (2 ^ m)) := ∑ g, (F g).leafSizeIn {a}
  have sum (A : Finset (Fin (2 ^ m))) :
      ∑ a ∈ A, w a = ∑ g, (F g).leafSizeIn A := by
    unfold w
    rw [Finset.sum_comm]
    simp only [Formula.sum_leafSizeIn_singleton]
  simpa only [sum, Formula.leafSizeIn_univ] using expect_sum_free hm R w

open Classical in
/-- We bound the chance that the first failure occurs in the next layer. The bound does not
need `i < h`; we take it so that `kill_next` can pass its hypothesis on. -/
public theorem kill_layer_le {m h i R r t : ℕ} (hm : 32 < m) (_hi : i < h) (ht : t ≤ r)
    (c : Circuit signature (2 ^ m) 1) (layer : Fin c.size → ℕ)
    (hsrc : ∀ g ∈ reusedGates c, ∀ a, ∀ j ∈ cutSources c ((c.program.lines g).wires a),
      layer j < layer g)
    (heval : ∀ (g : Fin c.size) (τ : reusedGates c → Bool) (x : BitString (2 ^ m)),
      (∀ a, ∀ j : reusedGates c, j.val ∈ cutSources c ((c.program.lines g).wires a) →
        τ j = c.program.trace interpretation x (.gate j.val)) →
      (expand c (reusedGates c) τ g).eval interpretation x =
        c.program.trace interpretation x (.gate g))
    (hleaf : ∀ (g : Fin c.size) (τ ν : reusedGates c → Bool) (A : Finset (Fin (2 ^ m))),
      (expand c (reusedGates c) τ g).leafSizeIn A =
        (expand c (reusedGates c) ν g).leafSizeIn A)
    (St : ℕ → PartialAssignment (Fin (2 ^ m)) → Prop)
    (hSt : ∀ j ρ, St j ρ ↔ ∀ g : reusedGates c, layer g.val < j → ∀ x,
      c.program.trace interpretation (ρ.fill x) (.gate g.val) =
        c.program.trace interpretation (ρ.fill (fun _ => false)) (.gate g.val))
    (B : (Fin R → Fin (2 ^ 48) → BinaryField m) → Prop)
    (hB : ∀ k, ¬ B k → St i (rounds hm k)) :
    (𝔼 z : (Fin R → Fin (2 ^ 48) → BinaryField m) ×
        (Fin r → Fin (2 ^ 48) → BinaryField m),
      if ¬ B z.1 ∧ ¬ St (i + 1) (rounds hm (Fin.append z.1 z.2))
      then (1 : ℚ≥0) else 0) ≤
    ((2 : ℚ≥0) ^ 32)⁻¹ ^ t * ((19 / 2 ^ 48 : ℚ≥0) ^ (r - t) *
      ((2 : ℚ≥0) ^ 32)⁻¹ ^ R * (2 * (c.size : ℚ≥0) + 1) +
      8 * ((reusedGates c).card : ℚ≥0)) := by
  let p := ((2 : ℚ≥0) ^ 32)⁻¹
  let a := (19 / 2 ^ 48 : ℚ≥0)
  let F := fun g : reusedGates c => expand c (reusedGates c) (fun _ => false) g.val
  let W (k : Fin R → Fin (2 ^ 48) → BinaryField m) :=
    ((∑ g, (F g).leafSizeIn (rounds hm k).free : ℕ) : ℚ≥0)
  have per (k : Fin R → Fin (2 ^ 48) → BinaryField m) :
      (𝔼 l : Fin r → Fin (2 ^ 48) → BinaryField m,
        if ¬ B k ∧ ¬ St (i + 1) (rounds hm (Fin.append k l)) then (1 : ℚ≥0) else 0) ≤
        p ^ t * (a ^ (r - t) * W k + 8 * (reusedGates c).card) := by
    let ρ := rounds hm k
    let τ := fun g : reusedGates c =>
      c.program.trace interpretation (ρ.fill (fun _ => false)) (.gate g.val)
    let G := fun g : reusedGates c => (expand c (reusedGates c) τ g.val).restrict ρ
    have bound := kill_rounds hm ht G
    rw [Fintype.card_coe] at bound
    refine le_trans ?_ (bound.trans ?_)
    · refine Finset.expect_le_expect fun l _ => ?_
      split
      · next hfail =>
        have earlier := (hSt i ρ).mp (hB k hfail.1)
        -- Every source of a gate through layer i belongs to an earlier layer.
        split
        · exact le_rfl
        · next hfixed =>
          exfalso
          apply hfail.2
          apply (hSt _ _).mpr
          intro g hg x
          have agree (y : BitString (2 ^ m)) :
              (G g).eval interpretation ((rounds hm l).fill y) =
                c.program.trace interpretation ((rounds hm (Fin.append k l)).fill y)
                  (.gate g.val) := by
            unfold G
            rw [Formula.eval_restrict, (rounds_append hm k l).1, Function.comp_apply]
            apply heval
            intro b j hj
            have hj' := lt_of_lt_of_le (hsrc _ g.property b _ hj) (Nat.le_of_lt_succ hg)
            exact (earlier j hj' _).symm
          rw [← agree, ← agree]
          exact of_not_not fun ne => hfixed ⟨g, x, fun _ => false, ne⟩
      · exact zero_le
    · have leaves : (∑ g, (G g).leafSize : ℕ) ≤ ∑ g, (F g).leafSizeIn ρ.free := by
        refine Finset.sum_le_sum fun g _ => ?_
        unfold F
        rw [hleaf _ _ τ]
        exact Formula.leafSize_restrict_le _ _
      exact mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr leaves) (by positivity)) _) (by positivity)
  have total : (∑ g, (F g).leafSize : ℕ) ≤ 2 * c.size + 1 :=
    (Nat.le_add_right _ _).trans (pieces_leafSize_le c (fun _ => false))
  have avg : (𝔼 k, W k) ≤ p ^ R * (2 * (c.size : ℚ≥0) + 1) := by
    refine (mean_leaves hm R F).trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact_mod_cast total
  rw [Fintype.expect_prod_type]
  refine (Finset.expect_le_expect fun k _ => per k).trans ?_
  rw [← Finset.mul_expect, Finset.expect_add_distrib, ← Finset.mul_expect,
    Fintype.expect_const, mul_assoc ((19 / 2 ^ 48 : ℚ≥0) ^ (r - t))]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left avg (by positivity)) _) (by positivity)

end PNP.ReuseDepthH
