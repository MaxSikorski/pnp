/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.GridRung
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CslibFrontier.Foundations.Data.Matrix.HamiltonianCycleSplit
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import PNP.AffineRung.Ring
import PNP.AffineRung.Padding
import PNP.AffineRung.Product
import PNP.AffineRung.Sum
import PNP.AffineRung.Phase
import PNP.AffineRung.Expansion

/-!
# Depth three over the two-element field

Suppose `Q`, a sum of at most `s` products of affine forms over `ZMod 2`, agrees with the
Hamiltonian cycle polynomial `HC_m` on every 0/1 matrix. An affine form is a polynomial of
total degree at most one (a constant plus a sum of variables). A product may have any
number of factors, and factors may repeat. Variable `m * i + j` of `Fin (m * m)` is the
entry in row `i` and column `j` (`Cslib.Circuits.Arithmetic.genericMatrix`). Over `ZMod 2`
every entry is 0 or 1, so the hypothesis says that `Q` and `HC_m` are the same function on
all `m × m` matrices over `ZMod 2`. They may still differ as polynomials, since `x ^ 2` and
`x` take the same values (`PNP.GridRung.exists_agreesOnZeroOne_ne`).
Over `ZMod 2`, `HC_m` of a 0/1 matrix is the parity of the number of Hamiltonian cycles of
that directed graph, not whether one exists. The bound comes from the mod-three count hidden
inside `HC_m` (the ring below); it says nothing about deciding whether a graph has a
Hamiltonian cycle.

For every `ℓ ≥ 1` with `300 * (ℓ + 1) ^ 2 ≤ m`, we have `2 ^ ℓ ≤ 5 * s`
(`summands_lower_bound`). The largest such `ℓ` is `⌊√(m / 300)⌋ - 1`, so `s ≥ 2 ^ ℓ / 5`,
which is at least `2 ^ (√(m / 300) - 2) / 5`. The bound says nothing for `m < 1200`, and for
`1200 ≤ m < 4800` it only rules out the zero polynomial. It gives `s ≥ 2` from `m = 4800`,
`s ≥ 13` from `m = 14700` and `s ≥ 1639` from `m = 58800`. The instance `no_one_product`
(`m = 4800`, `ℓ = 3`, `s = 1`) only shows that the conclusion can rule something out; it is
not a strong bound. `HC_m` itself meets the hypotheses with `(m - 1)!` products
(`hc_meets_hypotheses`), so the headline is not vacuous.

On a three-lane ring a zero sends each lane straight ahead and a one shifts every lane
by one. After a lap the shift is the number of ones modulo three. The surviving edges
form one cycle exactly when the number of ones is not divisible by three. Start with
`m / 3` layers (rounded down) and split vertices to reach size `m`. Fix the last bit first
to zero and then to one, leaving `n = m / 3 - 1` free bits, so `100 * (ℓ + 1) ^ 2 ≤ n + 1`.
In each case a polynomial of degree at most `ℓ` can approximate each product with errors
on at most `1 / 2 ^ ℓ` of the inputs. A linear combination of the two sums recovers the
mod-three phase (a primitive cube root raised to the number of ones) wherever both sums
are right. A polynomial of this degree agrees with the phase on at most `3 / 5` of the
inputs, so the errors of at most `2 * s` approximations must cover at least `2 / 5`.

This is the Razborov–Smolensky method (Razborov 1987, Smolensky 1987). Grigoriev and
Razborov (2000) prove stronger depth-three bounds over finite fields, the two-element field
included. Combined with the ring reduction above they would give `2 ^ Ω(m)` products for
`HC_m`; that combination is ours, is stated in no source we found and is not checked in
Lean. The bound here is only `2 ^ ℓ / 5` with `ℓ = ⌊√(m / 300)⌋ - 1`. We worked out the
reduction and constants on 2026-12-12.

NOT proved here is any bound for depth four or more (for example sums of products of
polynomials of degree two), for general arithmetic or Boolean circuits, for formulas, or
over a field other than `ZMod 2`. Read as a Boolean circuit this class is one depth-three
shape (an XOR of ANDs of XORs), and nothing is claimed beyond it. This is known
mathematics. It gives no new lower bound and says nothing about whether P equals NP.
-/

@[expose] public section

namespace PNP.AffineRung

open MvPolynomial Cslib Cslib.BitString Cslib.Circuits.Arithmetic Cslib.Circuits.Boolean
open PNP.GridRung

/-- `Q` is a sum of at most `s` products of affine forms over the two-element field. An
affine form is a polynomial of total degree at most one: a constant plus a sum of variables.
Each product has its own number of factors and factors may repeat; the empty product is one
and the empty sum is zero. -/
def SumOfAffineProducts {σ : Type} (Q : MvPolynomial σ (ZMod 2)) (s : ℕ) : Prop :=
  ∃ k ≤ s, ∃ d : Fin k → ℕ, ∃ f : ∀ j, Fin (d j) → MvPolynomial σ (ZMod 2),
    (∀ j i, (f j i).totalDegree ≤ 1) ∧ Q = ∑ j, ∏ i, f j i

/-- Each layer leads to the next, wrapping back to the first. A zero keeps the lane,
and a one moves one lane forward modulo three. -/
noncomputable def ringMatrix (n : ℕ) :
    Matrix (Fin n × ZMod 3) (Fin n × ZMod 3) (MvPolynomial (Fin n) (ZMod 2)) :=
  Matrix.of fun u v =>
    if v.1 = finRotate n u.1 then
      if v.2 = u.2 then 1 + X u.1 else if v.2 = u.2 + 1 then X u.1 else 0
    else 0

/-- On 0/1 inputs the cycle sum of the ring is one exactly when the number of ones is not
divisible by three (`modGate 3`). -/
theorem eval_ringMatrix {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    eval (bitVal (ZMod 2) ∘ x) (ringMatrix n).hamiltonianCycleSum =
      bitVal (ZMod 2) (modGate 3 n x) := by
  exact eval_ringMatrix_aux hn x

/-- Splitting vertices pads the ring to any order `m ≥ 3 * n`. The resulting affine
substitution preserves the cycle sum as a polynomial. -/
theorem pad_ringMatrix {n m : ℕ} (hn : 1 ≤ n) (hm : 3 * n ≤ m) :
    ∃ g : Fin (m * m) → MvPolynomial (Fin n) (ZMod 2),
      (∀ i, (g i).totalDegree ≤ 1) ∧
      aeval g ((hcFamily (ZMod 2)).poly m) = (ringMatrix n).hamiltonianCycleSum := by
  exact pad_ringMatrix_aux hn hm

local notation "K" => AlgebraicClosure (ZMod 2)

open scoped Classical in
/-- Some function of degree at most `ℓ` on the cube (a combination, with coefficients in the
algebraic closure `K` of `ZMod 2`, of products of at most `ℓ` input bits) differs from `f` on
at most an `s / 2 ^ ℓ` fraction of the `2 ^ n` inputs. Working in `K` provides a primitive
cube root of unity. -/
def Approximable {n : ℕ} (f : BitString n → K) (ℓ s : ℕ) : Prop :=
  ∃ A ∈ lowDegree K (Fin n) ℓ,
    (Finset.univ.filter fun x => A x ≠ f x).card * 2 ^ ℓ ≤ s * 2 ^ n

/-- A product is an AND of the bits given by its factors. The approximation error bound
is independent of the number of factors. -/
theorem approx_product {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (f : Fin d → MvPolynomial (Fin n) (ZMod 2))
    (hf : ∀ i, (f i).totalDegree ≤ 1) :
    Approximable (fun x : BitString n =>
      algebraMap (ZMod 2) K (eval (bitVal (ZMod 2) ∘ x) (∏ i, f i))) ℓ 1 := by
  exact approx_product_aux hℓ f hf

/-- Adding the approximations keeps the degree bound and adds at most their error counts. -/
theorem approx_sum {n k ℓ s : ℕ} (hk : k ≤ s) (f : Fin k → BitString n → K)
    (hf : ∀ j, Approximable (f j) ℓ 1) : Approximable (∑ j, f j) ℓ s := by
  exact approx_sum_aux hk f hf

/-- The two choices of the last bit distinguish the three residues. With `w` the weight of
`x` and `H b` the 0/1 value of `(w + b) % 3 ≠ 0`, we have `ω ^ w = ω ^ 2 * H false + H true`.
So interpolating the phase costs at most the sum of the two error counts. -/
theorem approx_phase {n ℓ s : ℕ} {ω : K} (hω : IsPrimitiveRoot ω 3)
    (h : ∀ b : Bool, Approximable (fun x : BitString n =>
      bitVal K (modGate 3 (n + 1) (Fin.snoc x b))) ℓ s) :
    Approximable (fun x : BitString n => ω ^ weight x) ℓ (2 * s) := by
  exact approx_phase_aux hω h

/-- The phase agreement bound forces errors on at least two fifths of the cube. -/
theorem phase_count {n ℓ s : ℕ} (hn : 100 * (ℓ + 1) ^ 2 ≤ n + 1)
    {ω : K} (hω : IsPrimitiveRoot ω 3)
    (h : Approximable (fun x : BitString n => ω ^ weight x) ℓ (2 * s)) :
    2 ^ ℓ ≤ 5 * s := by
  classical
  obtain ⟨A, hA, herr⟩ := h
  let good := Finset.univ.filter fun x : BitString n => A x = ω ^ weight x
  let bad := Finset.univ.filter fun x : BitString n => A x ≠ ω ^ weight x
  have htotal : good.card + bad.card = 2 ^ n := by
    simp only [good, bad, ne_eq, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hagree : 10 * good.card ≤ 6 * 2 ^ n :=
    (Nat.mul_le_mul_left 10 (card_agree_phaseChar_le (hω.ne_zero (by decide))
      (hω.ne_one (by decide)) hA)).trans (ten_mul_card_filter_card_le_le n ℓ hn)
  have he : 2 * 2 ^ n ≤ 5 * bad.card := by omega
  refine Nat.le_of_mul_le_mul_left (c := 2 * 2 ^ n) ?_ (by positivity)
  calc
    2 * 2 ^ n * 2 ^ ℓ ≤ 5 * bad.card * 2 ^ ℓ := Nat.mul_le_mul_right _ he
    _ = 5 * (bad.card * 2 ^ ℓ) := Nat.mul_assoc ..
    _ ≤ 5 * (2 * s * 2 ^ n) := Nat.mul_le_mul_left 5 herr
    _ = 2 * 2 ^ n * (5 * s) := by ring

/-- **The depth-three bound (known; the Razborov–Smolensky method).** If `Q`, a sum of at
most `s` products of affine forms over `ZMod 2`, takes the same value as `HC_m` at every 0/1
matrix (over `ZMod 2`, that is every matrix), then `2 ^ ℓ ≤ 5 * s` for every `ℓ ≥ 1` with
`300 * (ℓ + 1) ^ 2 ≤ m`. So `s ≥ 2 ^ ℓ / 5` with `ℓ = ⌊√(m / 300)⌋ - 1`, which is at least
`2 ^ (√(m / 300) - 2) / 5`; for `m < 1200` this says nothing. -/
theorem summands_lower_bound {m s ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hm : 300 * (ℓ + 1) ^ 2 ≤ m)
    (Q : MvPolynomial (Fin (m * m)) (ZMod 2))
    (ha : AgreesOnZeroOne Q ((hcFamily (ZMod 2)).poly m)) (hs : SumOfAffineProducts Q s) :
    2 ^ ℓ ≤ 5 * s := by
  -- One layer supplies the last bit. The remaining layers carry the free inputs.
  let n := m / 3 - 1
  have hpos := Nat.one_le_pow 2 (ℓ + 1) (by omega)
  have hn : 100 * (ℓ + 1) ^ 2 ≤ n + 1 := by omega
  obtain ⟨g, hg, hpad⟩ := pad_ringMatrix (n := n + 1) (m := m) (by omega) (by omega)
  have : NeZero ((3 : ℕ) : ZMod 2) := ⟨by decide⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K 3
  apply phase_count hn hω
  apply approx_phase hω
  intro b
  -- First substitute the padded ring entries, then fix the last bit to b.
  let z : Fin (n + 1) → MvPolynomial (Fin n) (ZMod 2) := Fin.snoc X (C (bitVal (ZMod 2) b))
  have hz : ∀ i, (z i).totalDegree ≤ 1 := by
    intro i
    cases i using Fin.lastCases <;> simp [z]
  obtain ⟨k, hk, d, f, hf, hQ⟩ := hs
  let F (j : Fin k) (i : Fin (d j)) := aeval z (aeval g (f j i))
  have hF (j : Fin k) (i : Fin (d j)) : (F j i).totalDegree ≤ 1 :=
    (totalDegree_aeval_le hz _).trans ((totalDegree_aeval_le hg _).trans (hf j i))
  have hsum := approx_sum hk _ fun j => approx_product hℓ (F j) (hF j)
  suffices heq : ∀ x : BitString n,
      eval (bitVal (ZMod 2) ∘ x) (aeval z (aeval g Q)) =
        bitVal (ZMod 2) (modGate 3 (n + 1) (Fin.snoc x b)) by
    convert hsum using 1
    funext x
    have h := congrArg (algebraMap (ZMod 2) K) (heq x)
    simpa only [hQ, map_sum, map_prod, Finset.sum_apply, F, bitVal, apply_ite,
      map_one, map_zero] using h.symm
  intro x
  have hsubst {σ τ : Type} (y : σ → ZMod 2) (r : τ → MvPolynomial σ (ZMod 2))
      (P : MvPolynomial τ (ZMod 2)) :
      eval y (aeval r P) = eval (fun i => eval y (r i)) P :=
    comp_aeval_apply r (aeval y) P
  have hlast : (fun i => eval (bitVal (ZMod 2) ∘ x) (z i)) =
      bitVal (ZMod 2) ∘ (Fin.snoc x b : BitString (n + 1)) := by
    funext i
    cases i using Fin.lastCases <;> simp [z]
  have hbit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hring (y : Fin (n + 1) → ZMod 2) :
      eval y (aeval g Q) = eval y (ringMatrix (n + 1)).hamiltonianCycleSum := by
    rw [← hpad]
    exact (hsubst y g Q).trans ((ha _ (fun _ => hbit _)).trans (hsubst y g _).symm)
  rw [hsubst, hlast, hring, eval_ringMatrix (by omega)]

/-- If `5 * s < 2 ^ ℓ` (with `ℓ ≥ 1` and `300 * (ℓ + 1) ^ 2 ≤ m`), no sum of at most `s`
products of affine forms over `ZMod 2` agrees with `HC_m` on every 0/1 matrix. -/
theorem no_short_affine_sum {m s ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hm : 300 * (ℓ + 1) ^ 2 ≤ m)
    (h : 5 * s < 2 ^ ℓ) :
    ¬ ∃ Q : MvPolynomial (Fin (m * m)) (ZMod 2),
      AgreesOnZeroOne Q ((hcFamily (ZMod 2)).poly m) ∧ SumOfAffineProducts Q s :=
  fun ⟨Q, ha, hs⟩ => h.not_ge (summands_lower_bound hℓ hm Q ha hs)

/-- The hypotheses can be met: `HC_m` agrees with itself, and expanding it over its `(m - 1)!`
Hamiltonian cycles writes it as a sum of that many products of variables. So
`summands_lower_bound` is not vacuous. -/
theorem hc_meets_hypotheses (m : ℕ) (hm : 1 ≤ m) :
    AgreesOnZeroOne ((hcFamily (ZMod 2)).poly m) ((hcFamily (ZMod 2)).poly m) ∧
      SumOfAffineProducts ((hcFamily (ZMod 2)).poly m) (Nat.factorial (m - 1)) := by
  exact hc_meets_hypotheses_aux m hm

/-- A sanity instance: `m = 4800` (with `ℓ = 3`) is the first order at which the headline
rules out a single product, of any length. It shows that the conclusion can rule something
out, not that the bound is strong. -/
theorem no_one_product :
    ¬ ∃ Q : MvPolynomial (Fin (4800 * 4800)) (ZMod 2),
      AgreesOnZeroOne Q ((hcFamily (ZMod 2)).poly 4800) ∧ SumOfAffineProducts Q 1 :=
  no_short_affine_sum (ℓ := 3) (by decide) (by decide) (by decide)

end PNP.AffineRung
