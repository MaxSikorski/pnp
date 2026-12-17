/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.AllFields
public import Mathlib.Combinatorics.Nullstellensatz

/-!
# The grid rung: agreeing with `HC_m` on a grid, under a degree cap

cslib-frontier proves that over a field of characteristic `p`, for all large `m`, every
arithmetic circuit that computes the Hamiltonian cycle polynomial `HC_m` as a formal polynomial
has more than `m ^ ((log₂ m)^(1/3) / 1600²)` nodes (`Cslib.Circuits.Arithmetic.size_gt_of_charP`,
Theorem M.3 of Anthropic's *VP ≠ VNP over every field*).

This file restates that bound for a hypothesis that looks weaker. Fix a finite set `S` of at
least two field elements. A polynomial `Q` agrees with `HC_m` on the grid `S ^ (m * m)` when the
two take the same value at every point whose coordinates all lie in `S` (`AgreesOnGrid`). By
itself that is weaker than `Q = HC_m`. But if every variable of `Q` also has degree below `#S`,
agreeing on the grid forces `Q = HC_m`: their difference vanishes on the grid, and every variable
of `HC_m` has degree at most one (`degreeOf_hc_le_one`), so Mathlib's
`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset` applies (`eq_of_agreesOnGrid`). So the same
lower bound holds for every circuit computing such a `Q` (`size_gt_of_agreesOnGrid`). The case
`S = {0, 1}` (`size_gt_of_agreesOnZeroOne`): a polynomial, with every variable of degree at most
one, that agrees with `HC_m` on all 0/1 inputs.

So this rung proves no new lower bound: under the degree cap its hypothesis is just `Q = HC_m`.
What it adds is the agreement notion the next rungs use (`AgreesOnZeroOne`), and the exact place
where they must go further, the degree cap. Without the cap the step fails: on 0/1 inputs
`x² = x`, so adding `x² - x` to `HC_m` keeps agreement on 0/1 inputs and gives a different
polynomial (`exists_agreesOnZeroOne_ne`). A circuit may compute such a polynomial, and then this
argument says nothing. The hypotheses can be met (`hc_meets_hypotheses`: `HC_m` itself, which some
circuit computes), so the headline is not vacuous.

We outlined the grid rung on 2026-12-08. The syntactic-degree rung is open. Can we rule out small
circuits of bounded syntactic degree (say `2 * m`, in place of the cap on each variable) that agree
with `HC_m` on 0/1 inputs? A cap below `m` would be trivial, since `HC_m` has degree `m`. The same
question over `ZMod 2` with a polynomial degree cap is open. Nothing here is a lower bound for
unrestricted Boolean circuits, and nothing is about whether P equals NP.
-/

@[expose] public section

namespace PNP.GridRung

open MvPolynomial Cslib.Circuits.Arithmetic

universe u

section Agreement

variable {R : Type*} [CommSemiring R] {σ : Type*}

/-- `Q` agrees with `P` on the grid `S ^ σ`: the two take the same value at every point whose
coordinates all lie in `S`. -/
def AgreesOnGrid (S : Finset R) (Q P : MvPolynomial σ R) : Prop :=
  ∀ x : σ → R, (∀ i, x i ∈ S) → eval x Q = eval x P

/-- `Q` agrees with `P` on every input whose coordinates are all `0` or `1`. -/
def AgreesOnZeroOne (Q P : MvPolynomial σ R) : Prop :=
  ∀ x : σ → R, (∀ i, x i = 0 ∨ x i = 1) → eval x Q = eval x P

end Agreement

/-- Every variable of the Hamiltonian cycle polynomial `HC_m` has degree at most one: each of its
monomials is `∏ i, x (i, π i)` for a permutation `π`, a product of distinct variables. -/
theorem degreeOf_hc_le_one {K : Type*} [CommSemiring K] (m : ℕ) (i : Fin (m * m)) :
    ((hcFamily K).poly m).degreeOf i ≤ 1 := by
  classical
  change (Matrix.hamiltonianCycleSum (genericMatrix K m)).degreeOf i ≤ 1
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.eq_zero (Matrix.hamiltonianCycleSum (genericMatrix K m)), degreeOf_zero]
    exact Nat.zero_le _
  unfold Matrix.hamiltonianCycleSum
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro σ _
  change (∏ j : Fin m, (X (finProdFinEquiv (j, σ j)) : MvPolynomial _ K)).degreeOf i ≤ 1
  apply (degreeOf_prod_le _ _ _).trans
  rw [Finset.sum_eq_single (finProdFinEquiv.symm i).1]
  · rw [degreeOf_X]
    split <;> decide
  · intro j _ hj
    apply degreeOf_X_of_ne
    intro h
    apply hj
    simpa using (congrArg (fun k => (finProdFinEquiv.symm k).1) h).symm
  · simp

/-- Two polynomials over an integral domain, with every variable of degree below `#S`, that agree
on the grid `S ^ σ` are equal: their difference vanishes on the grid
(`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`). -/
theorem eq_of_agreesOnGrid {R : Type*} [CommRing R] [IsDomain R] {σ : Type*} [Finite σ]
    {S : Finset R} {Q P : MvPolynomial σ R} (hQ : ∀ i, Q.degreeOf i < S.card)
    (hP : ∀ i, P.degreeOf i < S.card) (h : AgreesOnGrid S Q P) : Q = P := by
  apply sub_eq_zero.mp
  refine eq_zero_of_eval_zero_at_prod_finset (Q - P) (fun _ => S) ?_ ?_
  · intro i
    exact (degreeOf_sub_le i Q P).trans_lt (max_lt (hQ i) (hP i))
  · intro x hx
    rw [map_sub, h x hx, sub_self]

/-- **The grid rung**. For every `p`, zero or prime, there is `m₀` such
that over every field `F` of characteristic `p` and for every `m ≥ m₀`: if `S` is a finite set of
at least two elements of `F`, `Q` is a polynomial in the `m * m` entries of an `m × m` matrix with
every variable of degree below `#S`, `Q` agrees with `HC_m` on the grid `S ^ (m * m)`, and an
arithmetic circuit with at most `s` nodes computes `Q` as a formal polynomial, then
`s > m ^ ((log₂ m)^(1/3) / 1600²)`. The `m₀` is the one of `size_gt_of_charP`. -/
theorem size_gt_of_agreesOnGrid (p : ℕ) (hp : p = 0 ∨ p.Prime) : ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ S : Finset F, 2 ≤ S.card →
      ∀ Q : MvPolynomial (Fin (m * m)) F, (∀ i, Q.degreeOf i < S.card) →
        AgreesOnGrid S Q ((hcFamily F).poly m) → ∀ s : ℕ, ComputedWithin Q s →
          (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s := by
  obtain ⟨m₀, h⟩ := size_gt_of_charP.{u} p hp
  refine ⟨m₀, fun F _ _ m hm S hS Q hQ hagree s hs => ?_⟩
  have hHC : ∀ i, ((hcFamily F).poly m).degreeOf i < S.card := fun i =>
    lt_of_le_of_lt (degreeOf_hc_le_one m i) (by omega)
  rw [eq_of_agreesOnGrid hQ hHC hagree] at hs
  exact (h F m hm s).1 hs

/-- **The 0/1 case.** For every `p`, zero or prime, there is `m₀` such that over every field `F`
of characteristic `p` and for every `m ≥ m₀`: an arithmetic circuit with at most `s` nodes that
computes a polynomial with every variable of degree at most one, agreeing with `HC_m` on all 0/1
inputs, has `s > m ^ ((log₂ m)^(1/3) / 1600²)`. -/
theorem size_gt_of_agreesOnZeroOne (p : ℕ) (hp : p = 0 ∨ p.Prime) : ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀,
      ∀ Q : MvPolynomial (Fin (m * m)) F, (∀ i, Q.degreeOf i ≤ 1) →
        AgreesOnZeroOne Q ((hcFamily F).poly m) → ∀ s : ℕ, ComputedWithin Q s →
          (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) < s := by
  obtain ⟨m₀, h⟩ := size_gt_of_agreesOnGrid.{u} p hp
  refine ⟨m₀, fun F _ _ m hm Q hQ hagree s hs => ?_⟩
  classical
  have hcard : ({0, 1} : Finset F).card = 2 := Finset.card_pair zero_ne_one
  refine h F m hm {0, 1} hcard.ge Q (fun i => hcard ▸ Nat.lt_succ_of_le (hQ i)) ?_ s hs
  exact fun x hx => hagree x fun i => by simpa using hx i

/-- The hypotheses can be met: `HC_m` itself has every variable of degree below every `#S ≥ 2`,
agrees with itself on every grid, and is computed by some circuit (summing the products of its
cycles). So the headline is not vacuous, and it contains the `HC_m` half of
`size_gt_of_charP`. -/
theorem hc_meets_hypotheses {F : Type*} [Field F] (m : ℕ) (S : Finset F) (hS : 2 ≤ S.card) :
    (∀ i, ((hcFamily F).poly m).degreeOf i < S.card) ∧
      AgreesOnGrid S ((hcFamily F).poly m) ((hcFamily F).poly m) ∧
      ∃ s, ComputedWithin ((hcFamily F).poly m) s := by
  refine ⟨fun i => lt_of_le_of_lt (degreeOf_hc_le_one m i) (by omega), fun _ _ => rfl, ?_⟩
  classical
  have h := ComputedWithin.sum (Finset.univ.filter fun σ : Equiv.Perm (Fin m) =>
      σ.IsCycleOn Set.univ) (f := fun σ => ∏ i, genericMatrix F m i (σ i))
    fun σ _ => ComputedWithin.prod Finset.univ fun i _ =>
      (computedWithin_X (K := F) (finProdFinEquiv (i, σ i)) : ComputedWithin _ 1)
  change ∃ s, ComputedWithin (Matrix.hamiltonianCycleSum (genericMatrix F m)) s
  exact ⟨_, by unfold Matrix.hamiltonianCycleSum; convert h⟩

/-- The degree cap cannot be dropped from the identity step: for `m ≥ 1`, some polynomial (for
instance `HC_m + x₀ ^ 2 - x₀`) agrees with `HC_m` on all 0/1 inputs and is not `HC_m`. -/
theorem exists_agreesOnZeroOne_ne {K : Type*} [CommRing K] [Nontrivial K] (m : ℕ) (hm : 0 < m) :
    ∃ Q : MvPolynomial (Fin (m * m)) K, AgreesOnZeroOne Q ((hcFamily K).poly m) ∧
      Q ≠ (hcFamily K).poly m := by
  let P : MvPolynomial (Fin (m * m)) K := (hcFamily K).poly m
  change ∃ Q : MvPolynomial (Fin (m * m)) K, AgreesOnZeroOne Q P ∧ Q ≠ P
  let j : Fin (m * m) := ⟨0, Nat.mul_pos hm hm⟩
  refine ⟨P + (X j ^ 2 - X j), ?_, ?_⟩
  · intro x hx
    simp only [map_add, map_sub, map_pow, eval_X]
    rcases hx j with hj | hj <;> simp [hj]
  · intro hQ
    have hzero : (X j : MvPolynomial _ K) ^ 2 - X j = 0 :=
      add_left_cancel (hQ.trans (add_zero _).symm)
    have hmonomial : Finsupp.single j (1 : ℕ) ≠ Finsupp.single j 2 :=
      fun h => (by decide : (1 : ℕ) ≠ 2) (Finsupp.single_injective j h)
    have hcoeff := congrArg (fun p : MvPolynomial (Fin (m * m)) K =>
      p.coeff (Finsupp.single j 2)) hzero
    simp [coeff_X_pow, coeff_X, hmonomial] at hcoeff

end PNP.GridRung
