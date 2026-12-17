/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin

/-!
# A tail bound for disjoint blocks

Choose a seed uniformly from a nonempty finite set. Each block has a nonnegative cost
that depends on the seed. A block clashes with itself and with any block sharing an
address. Suppose that products of costs for `q` pairwise non-clashing blocks average
as if the blocks were independent (H1). Suppose also that for every seed and every
block, `2 * q` times the total cost of its clashes is at most `t` (H2). If the sum of
the mean costs is `μ` and `t > 0`, the chance that the total cost reaches `t` is at
most `(2 * μ / t) ^ q`. The main statement also covers `t = 0`.

On paper, sum the products of costs over all ordered, pairwise non-clashing tuples.
Start with the empty tuple of weight one. On the event that the total reaches `t`,
each prefix of length less than `q` excludes cost at most `t / 2` by H2. Summing over
all possible next blocks therefore multiplies the sum by at least `t / 2` at each
step. By induction the sum at length `q` is at least `(t / 2) ^ q` on this event.
By H1 its expectation is at most `μ ^ q`, since we can include all ordered tuples
after factoring the averages. Markov's inequality gives the bound.

This is the finite probability step in our lookahead sketch (2026-12-09).
We checked the argument on 2026-12-09 and 2026-12-12. We wrote out the full
argument on paper on 2026-12-12.

Proved in Lean here (2026-12-12), with no gaps and only the standard three axioms:
this inequality, its address-set form, its two corollaries and a four-block example.
NOT proved in Lean are the other steps the lookahead argument needs: splitting a
circuit's cost into blocks that satisfy H1 and H2 (the block plumbing); showing that
conditioning on inputs read in earlier, adaptively chosen rounds keeps the remaining
random choices uniform (the adaptive conditioning lemma); and building the small
explicit circuit the argument needs within the size cutoff (the center circuit). The
rest of the lookahead argument is on paper only and would apply only at sizes beyond
physical reach. This file makes no claim about circuits or about whether P equals NP.
-/

@[expose] public section

namespace PNP.BlockTail

open scoped BigOperators Finset

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- H1. The product average factors on every admissible ordered `q`-tuple. -/
def Factors (clash : ι → ι → Prop) (q : ℕ) (Y : ι → Ω → ℚ≥0) : Prop :=
  ∀ a : Fin q → ι, Pairwise (fun i j => ¬ clash (a i) (a j)) →
    (𝔼 x, ∏ i, Y (a i) x) = ∏ i, (𝔼 x, Y (a i) x)

/-- H2. A single choice excludes only a bounded total cost, for every seed. -/
def ClashBound (clash : ι → ι → Prop) [DecidableRel clash] (q : ℕ)
    (Y : ι → Ω → ℚ≥0) (t : ℚ≥0) : Prop :=
  ∀ i x, 2 * (q : ℚ≥0) * (∑ j ∈ Finset.univ.filter (clash i), Y j x) ≤ t

/-- The fraction of seeds on which the total cost reaches the threshold. -/
def tailProb (Y : ι → Ω → ℚ≥0) (t : ℚ≥0) : ℚ≥0 :=
  𝔼 x, if t ≤ ∑ i, Y i x then (1 : ℚ≥0) else 0

variable [Nonempty Ω] {clash : ι → ι → Prop} [DecidableRel clash]
  [Std.Refl clash] [Std.Symm clash] {q : ℕ} {Y : ι → Ω → ℚ≥0} {t : ℚ≥0}

-- Each excluded block occurs in at least one of the k clash sums.
omit [Fintype Ω] [Nonempty Ω] [Std.Refl clash] [Std.Symm clash] in
private theorem extension_cost (h₂ : ClashBound clash q Y t) (x : Ω) (hx : t ≤ ∑ i, Y i x)
    {k : ℕ} (hk : k < q) (a : Fin k → ι) :
    t / 2 ≤ ∑ j ∈ Finset.univ.filter (fun j => ∀ i, ¬ clash (a i) j), Y j x := by
  let allowed := fun j => ∀ i, ¬ clash (a i) j
  have excluded : (∑ j ∈ Finset.univ.filter (fun j => ¬ allowed j), Y j x) ≤
      ∑ i, ∑ j ∈ Finset.univ.filter (clash (a i)), Y j x := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    · next h =>
      obtain ⟨i, hi⟩ := not_forall.mp h
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
      rw [ite_eq_left (not_not.mp hi)]
    · exact zero_le
  have half : (∑ i, ∑ j ∈ Finset.univ.filter (clash (a i)), Y j x) ≤ t / 2 := by
    have hq : 0 < (q : ℚ≥0) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
    apply (le_div_iff₀' two_pos).mpr
    apply (mul_le_mul_iff_right₀ hq).mp
    rw [← mul_assoc, mul_comm (q : ℚ≥0), Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Fin k, t := Finset.sum_le_sum fun i _ => h₂ (a i) x
      _ = k * t := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_left (Nat.cast_le.mpr hk.le) t
  apply le_of_add_le_add_right (a := t / 2)
  rw [add_halves]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ allowed] at hx
  exact hx.trans (add_le_add_right (excluded.trans half) _)

-- Test the whole clash matrix, including the diagonal, by finite enumeration.
private def tuples (clash : ι → ι → Prop) [DecidableRel clash] (k : ℕ) : Finset (Fin k → ι) :=
  Finset.univ.filter fun a => ∀ i j, clash (a i) (a j) ↔ i = j

omit [Fintype ι] [DecidableRel clash] [Std.Symm clash] in
private theorem diagonal_iff_pairwise {k : ℕ} (a : Fin k → ι) :
    (∀ i j, clash (a i) (a j) ↔ i = j) ↔ Pairwise (fun i j => ¬ clash (a i) (a j)) := by
  constructor
  · exact fun h i j hij hc => hij ((h i j).mp hc)
  · intro h i j
    exact ⟨fun hc => by_contra fun hij => h hij hc, by rintro rfl; exact Std.Refl.refl _⟩

-- Split off the new choice with Fin.cons, summing over every possible extension.
omit [Fintype Ω] [Nonempty Ω] in
private theorem pow_le_tuple_sum (h₂ : ClashBound clash q Y t) (x : Ω)
    (hx : t ≤ ∑ i, Y i x) (k : ℕ) (hk : k ≤ q) :
    (t / 2) ^ k ≤ ∑ a ∈ tuples clash k, ∏ i, Y (a i) x := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [pow_succ']
    refine (mul_le_mul_right (ih (Nat.le_of_succ_le hk)) _).trans ?_
    rw [Finset.mul_sum]
    conv_rhs =>
      rw [tuples, Finset.sum_filter, ← (Fin.consEquiv (fun _ : Fin (k + 1) => ι)).sum_comp,
        Fintype.sum_prod_type_right]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (tuples clash k)))
    refine Finset.sum_le_sum fun a ha => ?_
    have hp := (diagonal_iff_pairwise a).mp (Finset.mem_filter.mp ha).2
    refine (mul_le_mul_left (extension_cost h₂ x hx hk a) _).trans ?_
    rw [Finset.sum_mul]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset
      (Finset.filter_subset (fun j => ∀ i, ¬ clash (a i) j) _))
    refine Finset.sum_le_sum fun j hj => ?_
    have h := (Finset.mem_filter.mp hj).2
    rw [ite_eq_left, Fin.prod_univ_succ]
    · simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, le_refl]
    · rw [diagonal_iff_pairwise]
      simp only [Fin.consEquiv_apply, pairwise_fin_succ_iff, Fin.cons_succ, Fin.cons_zero]
      exact ⟨h, fun i hc => h i (Std.Symm.symm _ _ hc), hp⟩

/-- The disjoint-block tail inequality for any reflexive symmetric clash relation. -/
theorem disjointBlockTail (h₁ : Factors clash q Y) (h₂ : ClashBound clash q Y t) :
    tailProb Y t * (t / 2) ^ q ≤ (∑ i, 𝔼 x, Y i x) ^ q := by
  by_cases hq : q = 0
  · simp only [hq, pow_zero, mul_one, tailProb]
    exact Finset.expect_le Finset.univ_nonempty fun x _ => by split <;> simp
  rw [tailProb, Finset.expect_mul]
  calc
    _ ≤ 𝔼 x, ∑ a ∈ tuples clash q, ∏ i, Y (a i) x := by
      refine Finset.expect_le_expect fun x _ => ?_
      split
      · next hx =>
        rw [one_mul]
        exact pow_le_tuple_sum h₂ x hx q le_rfl
      · rw [zero_mul]
        exact zero_le
    _ = ∑ a ∈ tuples clash q, ∏ i, 𝔼 x, Y (a i) x := by
      rw [Finset.expect_sum_comm]
      exact Finset.sum_congr rfl fun a ha =>
        h₁ a ((diagonal_iff_pairwise a).mp (Finset.mem_filter.mp ha).2)
    _ ≤ _ := by
      rw [Fintype.sum_pow]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The address-set statement from the sketch. Even an empty block clashes with itself. -/
theorem disjointBlockTail_fin :
    ∀ (n u v q : ℕ) [NeZero n]
      (A : Fin u → Finset (Fin v)) (Y : Fin u → Fin n → ℚ≥0) (t : ℚ≥0),
      let clash := fun i j => i = j ∨ ¬ Disjoint (A i) (A j)
      (∀ a : Fin q → Fin u, Pairwise (fun i j => ¬ clash (a i) (a j)) →
        (𝔼 x, ∏ i, Y (a i) x) = ∏ i, (𝔼 x, Y (a i) x)) →
      (∀ i x, 2 * (q : ℚ≥0) *
        (∑ j ∈ Finset.univ.filter (clash i), Y j x) ≤ t) →
      (𝔼 x, if t ≤ ∑ i, Y i x then (1 : ℚ≥0) else 0) * (t / 2)^q
        ≤ (∑ i, 𝔼 x, Y i x)^q := by
  intro n u v q _ A Y t clash h₁ h₂
  let : Std.Refl clash := ⟨fun _ => Or.inl rfl⟩
  let : Std.Symm clash :=
    ⟨fun _ _ h => h.imp Eq.symm (fun hn hd => hn hd.symm)⟩
  exact disjointBlockTail (clash := clash) (Y := Y) (q := q) (t := t) h₁ h₂

/-- For positive `t` this is the bound `(2 * μ / t) ^ q` with the denominator cleared. -/
theorem tailProb_mul_pow_le (h₁ : Factors clash q Y) (h₂ : ClashBound clash q Y t) :
    tailProb Y t * t ^ q ≤ (2 * ∑ i, 𝔼 x, Y i x) ^ q := by
  have h := mul_le_mul_left (disjointBlockTail h₁ h₂) (2 ^ q)
  rwa [mul_assoc, ← mul_pow, div_mul_cancel₀ _ two_pos.ne', ← mul_pow, mul_comm _ 2] at h

/-- If twice the mean is at most a quarter of the positive threshold, the tail probability
is at most `(1 / 4) ^ q`. -/
theorem tailProb_le_quarter_pow (h₁ : Factors clash q Y) (h₂ : ClashBound clash q Y t)
    (ht : 0 < t) (hμ : 8 * (∑ i, 𝔼 x, Y i x) ≤ t) :
    tailProb Y t ≤ (1 / 4) ^ q := by
  apply (mul_le_mul_iff_left₀ (pow_pos ht q)).mp
  refine (tailProb_mul_pow_le h₁ h₂).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ zero_le
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by norm_num : (0 : ℚ≥0) < 4),
    ← mul_assoc, show (4 : ℚ≥0) * 2 = 8 by norm_num]
  exact hμ

/-- Four blocks with distinct addresses, `q = 2` and `t = 4`. Seed zero activates all
four. Each other seed activates just one, with two such seeds per block. The tail
probability is `1 / 9` and the bound is `4 / 9`. -/
theorem fourBlocks_nonvacuous :
    let A := fun i : Fin 4 => ({i} : Finset (Fin 4))
    let clash := fun i j => i = j ∨ ¬ Disjoint (A i) (A j)
    let Y := fun (i : Fin 4) (x : Fin 9) =>
      if x.val = 0 ∨ (x.val - 1) / 2 = i.val then (1 : ℚ≥0) else 0
    let p := tailProb Y 4
    let μ := ∑ i, 𝔼 x, Y i x
    ¬ clash 0 1 ∧ Factors clash 2 Y ∧ ClashBound clash 2 Y 4 ∧
      p = 1 / 9 ∧ μ = 4 / 3 ∧ p * (4 / 2) ^ 2 ≤ μ ^ 2 := by
  unfold Factors ClashBound Pairwise
  decide +kernel

end PNP.BlockTail
