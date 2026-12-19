/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.MCSP.PolynomialRestriction
import CslibFrontier.Probability.KWiseIndependent

/-!
# Which addresses stay free?

We adapt the product argument for the mean free count from cslib-frontier's
`MCSP/PolynomialRestriction.lean` (copyright 2026 Uladzislau Artsemyeu, Apache-2.0).
We use it for both single addresses and pairs of distinct addresses.
-/

namespace PNP.ReuseDepth

open Cslib Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators

variable {m d : ℕ}

-- The all-zero and all-one completions disagree exactly at the free addresses.
private theorem free_through_list (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) (i : Fin (2 ^ m)) :
    polynomialRestrictions hm b cs i = none ↔ ∀ c ∈ cs, polynomialRestriction hm c b i = none := by
  have free (ρ : PartialAssignment (Fin (2 ^ m))) :
      ρ i = none ↔ ρ.fill (fun _ => false) i ≠ ρ.fill (fun _ => true) i := by
    cases e : ρ i <;> simp [PartialAssignment.fill, e]
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [free, List.forall_mem_cons]
    simp only [← ih]
    simp only [fill_polynomialRestrictions, List.foldr_cons]
    simp only [← fill_polynomialRestrictions]
    cases e : polynomialRestriction hm c b i <;> simp [e, ← free]

/-- We can split a list of seeds into two parts. The prefix fixes its entries first. -/
public theorem restrictions_append (hm : 32 < m) {r s : ℕ}
    (ks : Fin r → Fin (2 ^ 48) → BinaryField m) (ls : Fin s → Fin (2 ^ 48) → BinaryField m) :
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn (Fin.append ks ls))).fill =
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill ∘
        (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ls)).fill ∧
    (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn (Fin.append ks ls))).free =
      (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).free ∩
        (polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ls)).free := by
  rw [List.ofFn_fin_append]
  constructor
  · funext x
    simp only [Function.comp_apply, fill_polynomialRestrictions, List.foldr_append]
  · ext i
    simp only [Finset.mem_inter, PartialAssignment.mem_free, free_through_list,
      List.mem_append, or_imp, forall_and]

private noncomputable def live (hm : m ≠ 0) (b : Fin m) (i : Fin (2 ^ m))
    (c : Fin d → BinaryField m) : ℚ≥0 :=
  if polynomialRestriction hm c b i = none then 1 else 0

private theorem live_prod (hm : m ≠ 0) (b : Fin m) {r : ℕ}
    (ks : Fin r → Fin d → BinaryField m) (i : Fin (2 ^ m)) :
    (if i ∈ (polynomialRestrictions hm b (List.ofFn ks)).free then (1 : ℚ≥0) else 0) =
      ∏ j, live hm b i (ks j) := by
  have h : i ∈ (polynomialRestrictions hm b (List.ofFn ks)).free ↔
      ∀ j, polynomialRestriction hm (ks j) b i = none := by
    rw [PartialAssignment.mem_free, free_through_list]
    simp [List.mem_ofFn]
  by_cases hall : ∀ j, polynomialRestriction hm (ks j) b i = none
  · simp [h.mpr hall, live, hall]
  rw [ite_eq_right (mt h.mp hall)]
  obtain ⟨j, hj⟩ := not_forall.mp hall
  exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [live, hj])).symm

private theorem expect_over_rounds (r : ℕ) (v : (Fin d → BinaryField m) → ℚ≥0) :
    (𝔼 ks : Fin r → Fin d → BinaryField m, ∏ j, v (ks j)) = (𝔼 c, v c) ^ r := by
  have h := (Probability.isKWiseIndependentHash_id
    (X := Fin r) (Y := Fin d → BinaryField m) r).expect_prod
      (T := Finset.univ) (by simp) (fun _ => v)
  simpa using h

/-- The probability that a given address stays free through all the rounds. -/
public theorem expect_survival (hm : m ≠ 0) (hd : 1 ≤ d) (b : Fin m) (r : ℕ)
    (i : Fin (2 ^ m)) :
    (𝔼 ks : Fin r → Fin d → BinaryField m,
      if i ∈ (polynomialRestrictions hm b (List.ofFn ks)).free then (1 : ℚ≥0) else 0) =
        ((2 : ℚ≥0) ^ b.val)⁻¹ ^ r := by
  simp_rw [live_prod, expect_over_rounds]
  have h := (isKWiseIndependentHash_polynomialRestriction_words (d := d) hm).expect_prod
    (T := {i}) (by simpa using hd)
    (fun _ w => if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0)
  exact congrArg (· ^ r) (by
    simpa only [Finset.prod_singleton, expect_decodeRestrictionWord_none] using! h)

/-- Two distinct addresses survive independently when each round has two or more coefficients. -/
public theorem expect_pair_survival (hm : m ≠ 0) (hd : 2 ≤ d) (b : Fin m) (r : ℕ)
    {i j : Fin (2 ^ m)} (hne : i ≠ j) :
    (𝔼 ks : Fin r → Fin d → BinaryField m,
      (if i ∈ (polynomialRestrictions hm b (List.ofFn ks)).free then (1 : ℚ≥0) else 0) *
      (if j ∈ (polynomialRestrictions hm b (List.ofFn ks)).free then (1 : ℚ≥0) else 0)) =
        (((2 : ℚ≥0) ^ b.val)⁻¹ ^ r) ^ 2 := by
  simp_rw [live_prod, ← Finset.prod_mul_distrib]
  rw [expect_over_rounds r (fun c => live hm b i c * live hm b j c), pow_right_comm]
  have h := (isKWiseIndependentHash_polynomialRestriction_words (d := d) hm).expect_prod
    (T := {i, j}) (by rwa [Finset.card_pair hne])
    (fun _ w => if decodeRestrictionWord b w = none then (1 : ℚ≥0) else 0)
  exact congrArg (· ^ r) (by
    simpa only [Finset.prod_pair hne, expect_decodeRestrictionWord_none, sq] using! h)

/-! ## The free count and the zero completion

We use two facts from cslib-frontier's `MCSP/PolynomialRestriction.lean` (copyright 2026
Uladzislau Artsemyeu, Apache-2.0). We keep their short names in this namespace so that
`bad_free_le`, `depthOne_budget` and `card_free_le_description` use the versions below through
`import all`. Each proof applies the corresponding library theorem directly.

The type on `ρ` puts the address space `Fin (2 ^ m)` in the body of `listAssignment`. This gives
it the same unfolding priority as `rounds`. When checking that the two assignments agree, the
kernel can unfold both together and compare their arguments without computing the restriction.
-/

private noncomputable def listAssignment (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) : PartialAssignment (Fin (2 ^ m)) :=
  let ρ : PartialAssignment (Fin (2 ^ m)) := polynomialRestrictions hm b cs
  ρ

private theorem expect_card_free_polynomialRestrictions_eq (hm : m ≠ 0) (hd : 1 ≤ d)
    (b : Fin m) (r : ℕ) :
    (𝔼 cs : Fin r → Fin d → BinaryField m,
      ((listAssignment hm b (List.ofFn cs)).free.card : ℚ≥0)) =
      (2 : ℚ≥0) ^ m * (((2 : ℚ≥0) ^ b.val)⁻¹) ^ r := by
  exact Cslib.MCSP.expect_card_free_polynomialRestrictions_eq hm hd b r

open Cslib.Circuits in
private theorem complexity_polynomialRestrictions_fill_false_le (hm : m ≠ 0) (b : Fin m)
    (cs : List (Fin d → BinaryField m)) :
    complexity interpretation (single ((truthTable m).symm
      ((listAssignment hm b cs).fill (fun _ => false)))) ≤
        1 + cs.length * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * b.val + 6) := by
  exact Cslib.MCSP.complexity_polynomialRestrictions_fill_false_le hm b cs

end PNP.ReuseDepth
