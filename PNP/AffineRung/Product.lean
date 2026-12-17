/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Gates
import CslibFrontier.Foundations.BooleanAnalysis.Mobius
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Approximating one product of affine forms

The factors take only the values zero and one. Read them as the inputs to one AND gate,
and evaluate their polynomials in the algebraic closure to bound the input degrees.
-/

namespace PNP.AffineRung

open MvPolynomial Cslib Cslib.BitString Cslib.Circuits.Boolean

local notation "K" => AlgebraicClosure (ZMod 2)

private theorem bitVal_eq_map (z : ZMod 2) :
    bitVal K (decide (z = 1)) = algebraMap (ZMod 2) K z := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h z with rfl | rfl <;> simp

private theorem factor_mem {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 2))
    (hp : p.totalDegree ≤ 1) :
    (fun x : BitString n => bitVal K (decide (eval (bitVal (ZMod 2) ∘ x) p = 1))) ∈
      lowDegree K (Fin n) 1 := by
  have h := eval_mem_lowDegree _ ((totalDegree_map_le (algebraMap (ZMod 2) K) p).trans hp)
  simp only [bitVal_eq_map, map_eval]
  simpa only [Function.comp_def, bitVal, apply_ite, map_zero, map_one] using h

open scoped Classical in
/-- `approx_product` with `Approximable` unfolded: read on the cube as an AND of the bits of
its factors, one product of affine forms differs from some function of degree at most `ℓ`
over `K` on at most a `1 / 2 ^ ℓ` fraction of the inputs, whatever the number of factors. -/
public theorem approx_product_aux {n d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (f : Fin d → MvPolynomial (Fin n) (ZMod 2)) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    ∃ A ∈ lowDegree K (Fin n) ℓ,
      (Finset.univ.filter fun x : BitString n =>
        A x ≠ algebraMap (ZMod 2) K (eval (bitVal (ZMod 2) ∘ x) (∏ i, f i))).card *
          2 ^ ℓ ≤ 1 * 2 ^ n := by
  let u (x : BitString n) (i : Fin d) := decide (eval (bitVal (ZMod 2) ∘ x) (f i) = 1)
  obtain ⟨A, hdeg, herr⟩ := Smolensky.exists_gate_approx (R := K) (p := 2) hℓ (.ac (.and d)) u
  refine ⟨fun x => A (fun i => bitVal K (u x i)), ?_, ?_⟩
  · simpa using hdeg 1 (fun i x => bitVal K (u x i)) (fun i => factor_mem (f i) (hf i))
  · have hprod (x : BitString n) :
        algebraMap (ZMod 2) K (eval (bitVal (ZMod 2) ∘ x) (∏ i, f i)) =
          bitVal K (Unbounded.extInterpretation (modGate 2) (.ac (.and d)) (u x)) := by
      simp only [map_prod, ← bitVal_eq_map]
      simp [u, bitVal, Fintype.prod_boole, Unbounded.extInterpretation, Unbounded.interpretation]
    simpa only [hprod, one_mul] using herr

end PNP.AffineRung
