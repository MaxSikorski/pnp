/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
import PNP.ReuseDepth.Survival

/-!
# Free positions when the first rounds leave part of the support free

If a position in the support stays free, we can pair it with every free position.
We average this count over all choices of the first rounds.
-/

namespace PNP.ReuseSupport

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP PNP.LimitedReuse
open scoped BigOperators

/-- We count pairs of free positions with the first in `U`. Each pair of distinct positions
contributes the square of the survival probability. On the diagonal we add the probability
itself. -/
public theorem expect_bad_free_pairs_le {m : ℕ} (hm : 32 < m) (q : ℕ) (U : Finset (Fin (2 ^ m))) :
    (𝔼 ks : Fin q → Fin (2 ^ 48) → BinaryField m,
      if Disjoint U (PNP.ReuseDepth.rounds hm ks).free then (0 : ℚ≥0)
        else ((PNP.ReuseDepth.rounds hm ks).free.card : ℚ≥0)) ≤
      U.card * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q * (1 + 2 ^ m * ((2 : ℚ≥0) ^ 32)⁻¹ ^ q) := by
  let free (ks : Fin q → Fin (2 ^ 48) → BinaryField m) := (PNP.ReuseDepth.rounds hm ks).free
  let X ks (i : Fin (2 ^ m)) : ℚ≥0 := if i ∈ free ks then 1 else 0
  let p := ((2 : ℚ≥0) ^ 32)⁻¹ ^ q
  have eq : PNP.ReuseDepth.rounds (r := q) hm =
      fun cs => polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn cs) := rfl
  have pair (i j : Fin (2 ^ m)) :
      (𝔼 ks, X ks i * X ks j) ≤ p ^ 2 + (if i = j then p else 0) := by
    by_cases h : i = j
    · subst j
      have diag (ks) : X ks i * X ks i = X ks i := by
        unfold X
        split <;> simp
      simp only [diag, ↓reduceIte]
      have mean : (𝔼 ks, X ks i) = p := by
        simp only [X, free, eq]
        exact PNP.ReuseDepth.expect_survival (d := 2 ^ 48) (by omega) (by decide) ⟨32, hm⟩ q i
      rw [mean]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right h, add_zero]
    simp only [X, free, eq]
    exact (PNP.ReuseDepth.expect_pair_survival (d := 2 ^ 48) (by omega) (by decide)
      ⟨32, hm⟩ q h).le
  have point (ks : Fin q → Fin (2 ^ 48) → BinaryField m) :
      (if Disjoint U (free ks) then (0 : ℚ≥0) else ((free ks).card : ℚ≥0)) ≤
        ∑ i ∈ U, ∑ j, X ks i * X ks j := by
    split
    · positivity
    · rename_i hbad
      obtain ⟨i, hiU, hi⟩ := Finset.not_disjoint_iff.mp hbad
      have hcard : ((free ks).card : ℚ≥0) = ∑ j, X ks i * X ks j := by
        simp [X, hi]
      rw [hcard]
      exact Finset.single_le_sum (f := fun i => ∑ j, X ks i * X ks j)
        (fun _ _ => by positivity) hiU
  refine (Finset.expect_le_expect fun ks _ => point ks).trans ?_
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j).trans_eq ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

end PNP.ReuseSupport
