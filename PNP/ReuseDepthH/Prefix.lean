/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The first failed layer

We keep every prefix that has failed so far, even if more rounds make its gates constant.
We charge only new failures when we append a block of rounds.
-/

namespace PNP.ReuseDepthH

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth PNP.ReuseDepth
open scoped BigOperators

open Classical in
/-- Outside a set of probability at most the sum of the prices, all layers are stable. -/
public theorem exists_failure_prefix {m h : ℕ} (hm : 32 < m) (e r : ℕ → ℕ) (P : ℕ → ℚ≥0)
    (St : ℕ → PartialAssignment (Fin (2 ^ m)) → Prop) (h0 : ∀ ρ, St 0 ρ)
    (split : ∀ j, ∃ E : (Fin (e j) → Fin (2 ^ 48) → BinaryField m) ×
        (Fin (r j) → Fin (2 ^ 48) → BinaryField m) ≃
        (Fin (e (j + 1)) → Fin (2 ^ 48) → BinaryField m),
      ∀ z, rounds hm (E z) = rounds hm (Fin.append z.1 z.2))
    (step : ∀ i < h, ∀ B : (Fin (e i) → Fin (2 ^ 48) → BinaryField m) → Prop,
      (∀ k, ¬ B k → St i (rounds hm k)) →
      (𝔼 z : (Fin (e i) → Fin (2 ^ 48) → BinaryField m) ×
          (Fin (r i) → Fin (2 ^ 48) → BinaryField m),
        if ¬ B z.1 ∧ ¬ St (i + 1) (rounds hm (Fin.append z.1 z.2))
        then (1 : ℚ≥0) else 0) ≤ P i) :
    ∃ B : (Fin (e h) → Fin (2 ^ 48) → BinaryField m) → Prop,
      (∀ k, ¬ B k → St h (rounds hm k)) ∧
      (𝔼 k, if B k then (1 : ℚ≥0) else 0) ≤ ∑ i ∈ Finset.range h, P i := by
  induction h with
  | zero =>
    exact ⟨fun _ => False, fun _ _ => h0 _, by simp⟩
  | succ j ih =>
    obtain ⟨B, good, bound⟩ := ih fun i hi => step i (Nat.lt_succ_of_lt hi)
    obtain ⟨E, append⟩ := split j
    let bad := fun k => B (E.symm k).1 ∨ ¬ St (j + 1) (rounds hm k)
    refine ⟨bad, fun k hk => of_not_not fun h => hk (.inr h), ?_⟩
    rw [Finset.sum_range_succ, ← Fintype.expect_equiv E
      (fun z => @ite ℚ≥0 (bad (E z)) (propDecidable _) 1 0) _ (fun _ => rfl)]
    have old := (Fintype.expect_comp_fst (β := Fin (r j) → Fin (2 ^ 48) → BinaryField m)
      (fun k => if B k then (1 : ℚ≥0) else 0)).trans_le bound
    refine le_trans ?_ (add_le_add old (step j (Nat.lt_succ_self j) B good))
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun z _ => ?_
    simp only [bad, E.symm_apply_apply, append]
    by_cases hb : B z.1 <;> simp [hb]

end PNP.ReuseDepthH
