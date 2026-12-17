/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.GridRung

/-!
# Multilinearization with a budget on repeated variables

We sum the products of the single-variable corrections over subsets of at most `k` variables.
Splitting the subsets according to whether they contain the first variable gives a recursion on
a list. On a monomial, a correction vanishes at an exponent of zero or one. At a larger exponent
the two terms of the correction have the same repeats in the rest of the list, so the induction
works with a separate budget for each monomial.
-/

namespace PNP.DegreeRung.Multilinearize

open MvPolynomial Cslib.Circuits.Arithmetic

variable {F σ : Type*} [Field F] [DecidableEq σ]

local notation "Poly" => MvPolynomial σ F

private noncomputable def substAt (i : σ) (c : F) : Poly →ₐ[F] Poly :=
  aeval (Function.update X i (C c))

private noncomputable def correction (i : σ) : Poly →+ Poly where
  toFun Q := (1 - X i) * substAt i 0 Q + X i * substAt i 1 Q - Q
  map_zero' := by simp
  map_add' P Q := by simp only [map_add, mul_add]; abel

private theorem substAt_monomial (i : σ) (c : F) (a : σ →₀ ℕ) (b : F) :
    substAt i c (monomial a b) = monomial (a.erase i) (b * c ^ a i) := by
  rw [substAt, aeval_monomial, algebraMap_eq, monomial_eq (s := a.erase i), C_mul, mul_assoc,
    ← Finsupp.mul_prod_erase' a i _ (fun _ => pow_zero _), Function.update_self, ← C_pow]
  congr 2
  refine Finsupp.prod_congr fun j hj => ?_
  rw [Finsupp.support_erase] at hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem correction_monomial (i : σ) (a : σ →₀ ℕ) (b : F) :
    correction i (monomial a b) =
      monomial (a.update i (min (a i) 1)) b - monomial a b := by
  change (1 - X i) * substAt i (0 : F) (monomial a b) +
    X i * substAt i (1 : F) (monomial a b) - monomial a b = _
  rw [substAt_monomial, substAt_monomial]
  by_cases h : a i = 0
  · have he : a.erase i = a := Finsupp.erase_of_notMem_support (by simpa using h)
    rw [min_eq_left (by omega : a i ≤ 1), Finsupp.update_self, h, he]
    simp
    ring
  · rw [min_eq_right (by omega : 1 ≤ a i), Finsupp.update_eq_single_add_erase, monomial_single_add]
    simp [h]

-- Each subset either omits the head, or uses its correction and spends one unit of the budget.
private noncomputable def truncated : List σ → ℕ → Poly →+ Poly
  | [], _ => AddMonoidHom.id _
  | _ :: _, 0 => AddMonoidHom.id _
  | i :: rest, k + 1 => truncated rest (k + 1) + (truncated rest k).comp (correction i)

section Exponents

variable [Fintype σ]

private noncomputable def cap (S : Finset σ) (a : σ →₀ ℕ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then min (a i) 1 else a i

private theorem cap_insert {i : σ} {S : Finset σ} (hi : i ∉ S) (a : σ →₀ ℕ) :
    cap (insert i S) a = cap S (a.update i (min (a i) 1)) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [cap, hi, Finsupp.update_apply]
  · simp [cap, h, Finsupp.update_apply]

private theorem truncated_monomial (L : List σ) (hn : L.Nodup) (k : ℕ) (a : σ →₀ ℕ) (b : F)
    (h : (L.toFinset.filter fun j => 2 ≤ a j).card ≤ k) :
    truncated L k (monomial a b) = monomial (cap L.toFinset a) b := by
  induction L generalizing a k with
  | nil => simp [truncated, cap]
  | cons i L ih =>
    have hi : i ∉ L.toFinset := by simpa using (List.nodup_cons.mp hn).1
    have hL := (List.nodup_cons.mp hn).2
    cases k with
    | zero =>
      have he := Finset.card_eq_zero.mp (Nat.le_zero.mp h)
      have hcap : cap (i :: L).toFinset a = a := by
        ext j
        change (if j ∈ (i :: L).toFinset then min (a j) 1 else a j) = a j
        by_cases hj : j ∈ (i :: L).toFinset
        · have hj' := Finset.filter_eq_empty_iff.mp he hj
          rw [ite_eq_left hj, min_eq_left (by omega : a j ≤ 1)]
        · rw [ite_eq_right hj]
      rw [hcap]
      rfl
    | succ k =>
      rw [List.toFinset_cons, cap_insert hi]
      change truncated L (k + 1) (monomial a b) + truncated L k (correction i (monomial a b)) = _
      rw [correction_monomial, map_sub]
      by_cases hr : 2 ≤ a i
      · have hnot : i ∉ L.toFinset.filter (fun j => 2 ≤ a j) := fun hj =>
          hi (Finset.mem_of_mem_filter _ hj)
        have ht : (L.toFinset.filter fun j => 2 ≤ a j).card ≤ k := by
          simpa [List.toFinset_cons, Finset.filter_insert, hr, Finset.card_insert_of_notMem hnot]
            using h
        have he : (L.toFinset.filter fun j => 2 ≤ (a.update i (min (a i) 1)) j) =
            L.toFinset.filter fun j => 2 ≤ a j :=
          Finset.filter_congr fun j hj => by
            simp [Finsupp.update_apply, ne_of_mem_of_not_mem hj hi]
        rw [ih hL _ a (Nat.le_succ_of_le ht), ih hL _ _ (he ▸ ht), ih hL _ a ht]
        abel
      · have ht : (L.toFinset.filter fun j => 2 ≤ a j).card ≤ k + 1 := by
          simpa [List.toFinset_cons, Finset.filter_insert, hr] using h
        rw [min_eq_left (by omega : a i ≤ 1), Finsupp.update_self, sub_self, add_zero]
        exact ih hL _ a ht

end Exponents

private theorem substAt_cost (i : σ) (c : F) {Q : Poly} {s : ℕ} (h : ComputedWithin Q s) :
    ComputedWithin (substAt i c Q) (5 * s) := by
  apply h.of_isAffineProjection
  refine ⟨Function.update X i (C c), fun j => ?_, rfl⟩
  by_cases hj : j = i
  · subst j
    exact Or.inl ⟨c, Function.update_self ..⟩
  · exact Or.inr ⟨j, 1, 0, by simp [Function.update_of_ne hj]⟩

private theorem correction_cost (i : σ) {Q : Poly} {s : ℕ} (h : ComputedWithin Q s) :
    ∃ t, ComputedWithin (correction i Q) t ∧ t + 1 ≤ 16 * (s + 1) := by
  have hx := computedWithin_X (K := F) i
  have hn := computedWithin_C (σ := σ) (-1 : F)
  have hleft := ((computedWithin_C (σ := σ) (1 : F)).add (hn.mul hx)).mul (substAt_cost i 0 h)
  have hright := hx.mul (substAt_cost i 1 h)
  have hsum := (hleft.add hright).add (hn.mul h)
  simp only [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg] at hsum
  exact ⟨_, hsum, by omega⟩

-- Counting one extra node makes the cost of joining two circuits by addition exactly additive.
private theorem truncated_cost (L : List σ) (k : ℕ) {Q : Poly} {s : ℕ} (h : ComputedWithin Q s) :
    ∃ t, ComputedWithin (truncated L k Q) t ∧ t + 1 ≤ (16 * (L.length + 1)) ^ k * (s + 1) := by
  induction L generalizing k Q s with
  | nil =>
    exact ⟨s, h, Nat.le_mul_of_pos_left _ (by positivity)⟩
  | cons i L ih =>
    cases k with
    | zero => exact ⟨s, h, by simp⟩
    | succ k =>
      let b := 16 * (L.length + 1)
      obtain ⟨p, hp, hpSize⟩ := ih (k + 1) h
      obtain ⟨v, hv, hvSize⟩ := correction_cost i h
      obtain ⟨q, hq, hqSize⟩ := ih k hv
      refine ⟨p + q + 1, hp.add hq, ?_⟩
      have hb : b + 16 = 16 * ((i :: L).length + 1) := by simp [b]; omega
      calc
        p + q + 1 + 1 = (p + 1) + (q + 1) := by omega
        _ ≤ b ^ (k + 1) * (s + 1) + b ^ k * (16 * (s + 1)) :=
          Nat.add_le_add hpSize (hqSize.trans (Nat.mul_le_mul_left _ hvSize))
        _ = (b + 16) * b ^ k * (s + 1) := by rw [pow_succ]; ring
        _ ≤ (b + 16) * (b + 16) ^ k * (s + 1) := by gcongr; omega
        _ = _ := by rw [← pow_succ', hb]

variable [Fintype σ]

private theorem eval_cap (x : σ → F) (hx : ∀ i, x i = 0 ∨ x i = 1) (a : σ →₀ ℕ) (b : F) :
    eval x (monomial a b) = eval x (monomial (cap Finset.univ a) b) := by
  simp only [eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rcases hx i with hi | hi
  · by_cases ha : a i = 0
    · simp [cap, ha, hi]
    · simp [cap, hi, ha, min_eq_right (by omega : 1 ≤ a i)]
  · simp [hi]

omit [DecidableEq σ] in
/-- A multilinear representative of the Boolean values, with an explicit circuit size bound. -/
public theorem exists_representative (k : ℕ) (Q : Poly) {s : ℕ}
    (hr : ∀ a ∈ Q.support, (a.support.filter fun i => 2 ≤ a i).card ≤ k)
    (hs : ComputedWithin Q s) :
    ∃ P : Poly, (∀ i, P.degreeOf i ≤ 1) ∧ PNP.GridRung.AgreesOnZeroOne Q P ∧
      ComputedWithin P ((16 * (Fintype.card σ + 1)) ^ k * (s + 1)) := by
  classical
  let L := (Finset.univ : Finset σ).toList
  have hexpand : truncated L k Q = ∑ a ∈ Q.support, monomial (cap Finset.univ a) (Q.coeff a) := by
    conv_lhs => rw [Q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have he : (Finset.univ.filter fun i => 2 ≤ a i) = a.support.filter fun i => 2 ≤ a i := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.mem_support_iff]
      omega
    have h : (L.toFinset.filter fun i => 2 ≤ a i).card ≤ k := by
      simpa only [L, Finset.toList_toFinset, he] using hr a ha
    simpa only [L, Finset.toList_toFinset] using
      truncated_monomial L (Finset.nodup_toList _) k a (Q.coeff a) h
  refine ⟨truncated L k Q, fun i => ?_, fun x hx => ?_, ?_⟩
  · rw [hexpand]
    apply (degreeOf_sum_le _ _ _).trans
    refine Finset.sup_le fun a ha => ?_
    rw [degreeOf_monomial_eq _ _ (mem_support_iff.mp ha)]
    simp [cap]
  · rw [hexpand, map_sum]
    conv_lhs => rw [Q.as_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => eval_cap x hx a _
  · obtain ⟨t, ht, hcost⟩ := truncated_cost L k hs
    apply ht.mono
    simpa [L] using (Nat.le_succ t).trans hcost

end PNP.DegreeRung.Multilinearize
