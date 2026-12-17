/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.GridRung
import PNP.DegreeRung.Multilinearize

/-!
# The repeat rung: few repeated variables per monomial

On the algebraic route (carry the method behind VP ≠ VNP toward Boolean circuits), we weaken
one hypothesis at a time in cslib-frontier's bound for the Hamiltonian cycle polynomial `HC_m`.
The grid rung (`GridRung.lean`) covers a circuit whose polynomial `Q` agrees with `HC_m` on 0/1
inputs, but only when each variable has degree at most one, forcing `Q = HC_m`. The next rung
is open. Can we rule out small circuits of syntactic degree at most, say, `2 * m` that agree with
`HC_m` on 0/1 inputs? Generic multilinearization of degree-`2m` circuits would put the permanent
in VP (Hrubeš's example), so that shortcut is ruled out. We need an argument special to `HC_m`.

We take a smaller step past the grid rung. A variable of a monomial is *repeated* when its exponent
is at least two (`AtMostRepeats`). For a variable `i` let `T'ᵢ Q = (1 - Xᵢ) Q[Xᵢ := 0] + Xᵢ Q[Xᵢ
:= 1] - Q`. If every monomial of `Q` has at most `k` repeated variables, the sum of `∏_{i ∈ S} T'ᵢ
Q` over all sets `S` of at most `k` variables is the multilinear polynomial agreeing with `Q` on
0/1 inputs (Möbius inversion over the repeated variables of each monomial). Each `T'ᵢ` costs a
constant factor in circuit size, so a circuit for `Q` with `s` nodes gives one for that
multilinear polynomial with about `(c * (N + 1)) ^ k * (s + 1)` nodes
(`computedWithin_of_atMostRepeats`), and the grid rung applies to it (`size_gt_of_atMostRepeats`).
The hypotheses can be met by a polynomial the grid rung does not cover
(`exists_atMostRepeats_one_beyond_gridRung`). The file also defines the syntactic degree of a
circuit (`syntacticDegree`, `ComputedWithinDegree`), which the next rung will need.

So this is the known `HC_m` bound transferred, with a polynomial loss for fixed `k`, to a larger
class of polynomials: no new lower bound in substance. NOT proved: the next rung (a syntactic
degree cap with no limit on repeats), the same over `ZMod 2` with polynomial degree, any lower
bound for Boolean circuits, and anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.DegreeRung

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

universe u v

/-- Addition takes the larger input degree, multiplication adds the input degrees, and constants
have degree zero. -/
def degreeInterp (F : Type u) : Interpretation (arithSignature F) ℕ
  | .add, x => max (x 0) (x 1)
  | .mul, x => x 0 + x 1
  | .const _, _ => 0

/-- The syntactic degree of output `j`, giving every circuit input degree one. -/
def syntacticDegree {F : Type u} {n k : ℕ} (c : Circuit (arithSignature F) n k) (j : Fin k) : ℕ :=
  c.eval (degreeInterp F) (fun _ => 1) j

/-- The syntactic degree bounds the total degree of the output polynomial. -/
theorem totalDegree_polynomial_le_syntacticDegree {F : Type u} [CommSemiring F] {n k : ℕ}
    (c : Circuit (arithSignature F) n k) (j : Fin k) :
    (c.polynomial j).totalDegree ≤ syntacticDegree c j := by
  have gate (op : ArithOp F) (a : Fin (ArithOp.arity F op) → MvPolynomial (Fin n) F)
      (b : Fin (ArithOp.arity F op) → ℕ) (h : ∀ i, (a i).totalDegree ≤ b i) :
      (arithInterpretationWith F C op a).totalDegree ≤ degreeInterp F op b := by
    cases op with
    | add => exact (totalDegree_add _ _).trans (max_le_max (h 0) (h 1))
    | mul => exact (totalDegree_mul _ _).trans (Nat.add_le_add (h 0) (h 1))
    | const t => exact (totalDegree_C t).le
  apply c.program.trace_rel (I := arithInterpretationWith F C) (J := degreeInterp F)
    (x := X) (y := fun _ => 1) (fun P d => P.totalDegree ≤ d) _ (fun _ => gate _) (c.outputs j)
  intro i
  rcases subsingleton_or_nontrivial F with hF | hF
  · rw [Subsingleton.eq_zero (X i : MvPolynomial (Fin n) F), totalDegree_zero]
    decide
  · exact (totalDegree_X i).le

/-- One circuit computes `Q` with at most `s` nodes and syntactic degree at most `D`. -/
def ComputedWithinDegree {F : Type u} {σ : Type v} [CommSemiring F] (Q : MvPolynomial σ F)
    (s D : ℕ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature F) n 1),
    n + c.size ≤ s ∧ syntacticDegree c 0 ≤ D ∧ rename x (c.polynomial 0) = Q

/-- The same circuit witnesses the size bound when we forget the degree bound. -/
theorem ComputedWithinDegree.computedWithin {F : Type u} {σ : Type v} [CommSemiring F]
    {Q : MvPolynomial σ F} {s D : ℕ} (h : ComputedWithinDegree Q s D) : ComputedWithin Q s := by
  obtain ⟨n, x, c, hs, _, hQ⟩ := h
  exact ⟨n, x, c, hs, hQ⟩

/-- A circuit of syntactic degree at most `D` computes a polynomial of total degree at most `D`. -/
theorem ComputedWithinDegree.totalDegree_le {F : Type u} {σ : Type v} [CommSemiring F]
    {Q : MvPolynomial σ F} {s D : ℕ} (h : ComputedWithinDegree Q s D) : Q.totalDegree ≤ D := by
  obtain ⟨n, x, c, _, hD, rfl⟩ := h
  exact (totalDegree_rename_le x _).trans ((totalDegree_polynomial_le_syntacticDegree c 0).trans hD)

/-- Each monomial of `Q` has at most `k` variables with exponent at least two. -/
def AtMostRepeats {F : Type u} {σ : Type v} [CommSemiring F] (k : ℕ)
    (Q : MvPolynomial σ F) : Prop :=
  ∀ a ∈ Q.support, {i ∈ a.support | 2 ≤ a i}.card ≤ k

/-- If every variable has degree at most one, no monomial has a repeated variable. -/
theorem atMostRepeats_zero_of_degreeOf_le_one {F : Type u} {σ : Type v} [CommSemiring F]
    {Q : MvPolynomial σ F} (hQ : ∀ i, Q.degreeOf i ≤ 1) : AtMostRepeats 0 Q := by
  intro a ha
  have hEmpty : {i ∈ a.support | 2 ≤ a i} = ∅ :=
    Finset.filter_false_of_mem fun i _ =>
      not_le_of_gt (Nat.lt_succ_of_le ((monomial_le_degreeOf i ha).trans (hQ i)))
  simp [hEmpty]

/-- If each monomial of `Q` has at most `k` repeated variables, a multilinear `P` that agrees
with `Q` on 0/1 inputs has a circuit with at most `(c * (N + 1)) ^ k * (s + 1)` nodes.
Here `s` bounds the size of the circuit for `Q`, `N` counts the variables, and `c` is an absolute
constant. -/
theorem computedWithin_of_atMostRepeats : ∃ c : ℕ, ∀ {F : Type u} [Field F] {σ : Type v}
    [Fintype σ] [DecidableEq σ] (k : ℕ) (Q P : MvPolynomial σ F) (s : ℕ),
    AtMostRepeats k Q → (∀ i, P.degreeOf i ≤ 1) → PNP.GridRung.AgreesOnZeroOne Q P →
    ComputedWithin Q s → ComputedWithin P ((c * (Fintype.card σ + 1)) ^ k * (s + 1)) := by
  refine ⟨16, ?_⟩
  intro F _ σ _ _ k Q P s hr hP ha hs
  classical
  obtain ⟨M, hM, hQM, hsize⟩ := Multilinearize.exists_representative k Q hr hs
  have hcard : ({0, 1} : Finset F).card = 2 := Finset.card_pair zero_ne_one
  have heq : M = P := by
    apply PNP.GridRung.eq_of_agreesOnGrid (S := {0, 1})
      (fun i => hcard ▸ Nat.lt_succ_of_le (hM i)) (fun i => hcard ▸ Nat.lt_succ_of_le (hP i))
    intro x hx
    have h01 (i) : x i = 0 ∨ x i = 1 := by simpa using hx i
    exact (hQM x h01).symm.trans (ha x h01)
  exact heq ▸ hsize

/-- The `HC_m` lower bound applies to the circuit size budget after paying the cost of
multilinearization. For fixed `k`, or `k` up to a sufficiently small multiple of
`(log m)^(1/3)`, the bound would rule out circuits of size `m ^ C` for each fixed `C` and
sufficiently large `m`. -/
theorem size_gt_of_atMostRepeats : ∃ c : ℕ, ∀ (p : ℕ), (p = 0 ∨ p.Prime) → ∃ m₀ : ℕ,
    ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ (k : ℕ) (Q : MvPolynomial (Fin (m * m)) F)
      (s : ℕ), AtMostRepeats k Q → PNP.GridRung.AgreesOnZeroOne Q ((hcFamily F).poly m) →
      ComputedWithin Q s →
        (m : ℝ) ^ (Real.logb 2 m ^ (1 / 3 : ℝ) / 1600 ^ 2) <
          (((c * (m * m + 1)) ^ k * (s + 1) : ℕ) : ℝ) := by
  obtain ⟨c, hc⟩ := computedWithin_of_atMostRepeats.{u, 0}
  refine ⟨c, fun p hp => ?_⟩
  obtain ⟨m₀, hgrid⟩ := PNP.GridRung.size_gt_of_agreesOnZeroOne.{u} p hp
  refine ⟨m₀, fun F _ _ m hm k Q s hr ha hs => ?_⟩
  have hdeg := PNP.GridRung.degreeOf_hc_le_one (K := F) m
  have hsize := hc k Q _ s hr hdeg ha hs
  simpa only [Fintype.card_fin] using hgrid F m hm _ hdeg (fun _ _ => rfl) _ hsize

private theorem cycleProduct_formula (F : Type u) [Field F] {m : ℕ} (π : Equiv.Perm (Fin m))
    (A : Finset (Fin m)) : ∃ f : Formula (arithSignature F) (m * m),
      f.eval (arithInterpretationWith F C) X = ∏ i ∈ A, genericMatrix F m i (π i) ∧
      f.eval (degreeInterp F) (fun _ => 1) = A.card := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨.gate (.const 1) Fin.elim0, ?_, rfl⟩
    change C 1 = _
    simp
  | insert i A hi ih =>
    obtain ⟨f, hf, hd⟩ := ih
    refine ⟨.gate .mul ![.input (finProdFinEquiv (i, π i)), f], ?_, ?_⟩
    · change genericMatrix F m i (π i) * f.eval _ X = _
      rw [hf, Finset.prod_insert hi]
    · change 1 + f.eval _ _ = _
      rw [hd, Finset.card_insert_of_notMem hi, Nat.add_comm]

private theorem cycleSum_formula (F : Type u) [Field F] (m : ℕ) (A : Finset (Equiv.Perm (Fin m))) :
    ∃ f : Formula (arithSignature F) (m * m),
      f.eval (arithInterpretationWith F C) X = ∑ π ∈ A, ∏ i, genericMatrix F m i (π i) ∧
      f.eval (degreeInterp F) (fun _ => 1) ≤ m := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨.gate (.const 0) Fin.elim0, ?_, Nat.zero_le _⟩
    change C 0 = _
    simp
  | insert π A hπ ih =>
    obtain ⟨f, hf, hd⟩ := ih
    obtain ⟨g, hg, he⟩ := cycleProduct_formula F π Finset.univ
    refine ⟨.gate .add ![g, f], ?_, ?_⟩
    · change g.eval _ X + f.eval _ X = _
      rw [hg, hf, Finset.sum_insert hπ]
    · change max (g.eval _ _) (f.eval _ _) ≤ m
      exact max_le (by simp [he]) hd

/-- **Non-vacuity, beyond the grid rung.** For every field and `m ≥ 2`, some polynomial with at
most one repeated variable per monomial agrees with `HC_m` on 0/1 inputs, has a variable of degree
greater than one (so the grid rung does not apply to it), and is computed by a circuit of syntactic
degree at most `m`. The witness is `HC_m + X e ^ 2 - X e` for one matrix entry `e`. It only shows
that the hypotheses can be met: a circuit for it gives one for `HC_m` with a few more gates, so the
grid rung already bounds its circuits up to a constant. -/
theorem exists_atMostRepeats_one_beyond_gridRung (F : Type u) [Field F] (m : ℕ) (hm : 2 ≤ m) :
    ∃ Q : MvPolynomial (Fin (m * m)) F, AtMostRepeats 1 Q ∧
      PNP.GridRung.AgreesOnZeroOne Q ((hcFamily F).poly m) ∧ (∃ i, 1 < Q.degreeOf i) ∧
      ∃ s, ComputedWithinDegree Q s m := by
  classical
  let P : MvPolynomial (Fin (m * m)) F := (hcFamily F).poly m
  let e : Fin (m * m) := ⟨0, Nat.mul_pos (by omega) (by omega)⟩
  let Q := P + X e ^ 2 - X e
  have hP (j) : P.degreeOf j ≤ 1 := PNP.GridRung.degreeOf_hc_le_one m j
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hsub : {j ∈ a.support | 2 ≤ a j} ⊆ {e} := by
      intro j hj
      by_contra h
      have hne : j ≠ e := by simpa using h
      have hdeg : Q.degreeOf j ≤ 1 := by
        apply (degreeOf_sub_le j _ _).trans
        apply max_le ((degreeOf_add_le j _ _).trans (max_le (hP j) ?_)) ?_
        · simp [degreeOf_X_pow_of_ne 2 hne]
        · simp [degreeOf_X_of_ne hne]
      have := (monomial_le_degreeOf j ha).trans hdeg
      have := (Finset.mem_filter.mp hj).2
      omega
    simpa using Finset.card_le_card hsub
  · intro x hx
    change eval x (P + X e ^ 2 - X e) = eval x P
    rcases hx e with he | he <;> simp [he]
  · refine ⟨e, ?_⟩
    have hlow : (P - X e).degreeOf e ≤ 1 :=
      (degreeOf_sub_le e _ _).trans (max_le (hP e) (by simp))
    have hlt : (P - X e).degreeOf e < ((X e : MvPolynomial _ F) ^ 2).degreeOf e := by
      simpa using Nat.lt_succ_of_le hlow
    have hQ : Q = X e ^ 2 + (P - X e) := by dsimp [Q]; ring
    rw [hQ, degreeOf_add_eq_of_degreeOf_lt hlt, degreeOf_X_self_pow]
    decide
  · obtain ⟨f, hf, hd⟩ := cycleSum_formula F m
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => π.IsCycleOn Set.univ)
    have hpoly : f.eval (arithInterpretationWith F C) X = P := by
      change _ = Matrix.hamiltonianCycleSum (genericMatrix F m)
      unfold Matrix.hamiltonianCycleSum
      convert hf
    let x : Formula (arithSignature F) (m * m) := .input e
    let square : Formula (arithSignature F) (m * m) := .gate .mul ![x, x]
    let negX : Formula (arithSignature F) (m * m) := .gate .mul ![.gate (.const (-1)) Fin.elim0, x]
    let out : Formula (arithSignature F) (m * m) := .gate .add ![.gate .add ![f, square], negX]
    refine ⟨_, m * m, id, out.toCircuit, le_rfl, ?_, ?_⟩
    · unfold syntacticDegree
      rw [Formula.eval_toCircuit]
      change max (max (f.eval _ _) (1 + 1)) (0 + 1) ≤ m
      exact max_le (max_le hd hm) (by omega)
    · rw [rename_id, AlgHom.id_apply]
      change out.toCircuit.eval (arithInterpretationWith F C) X 0 = Q
      rw [Formula.eval_toCircuit]
      change f.eval _ X + X e * X e + C (-1 : F) * X e = Q
      simp [hpoly, Q, pow_two, sub_eq_add_neg]

end PNP.DegreeRung
