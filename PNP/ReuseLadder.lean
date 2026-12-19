/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CutWidth
public import PNP.Hybrid
public import PNP.ReuseDepth

/-!
# The reuse ladder at the cubic MCSP cutoff

On the reuse route (hardness magnification for MCSP: what does it cost a circuit to reuse a gate?)
we ask how many gates it takes to decide whether a truth table of length `N = 2 ^ m` has a
De Morgan circuit at or below the cubic cutoff. The open hypothesis asks that for each fixed
`c > 0`, at some arity `m` every circuit deciding this slice needs more than `threshold c m`
gates. We restate our earlier bounds in those terms, keeping their limits on reuse.
The hypothesis is `MCSPHardAtCutoff` from `Conditional.lean`: the hypothesis of hardness
magnification for MCSP (McKay, Murray and Williams 2019) as cslib-frontier specializes it,
with the threshold fixed to the cubic cutoff.

* `MCSPHardOn` asks for the inequality within a class of circuits at arbitrarily large arities
  (`mcspHardOn_iff_forall_exists_ge`), so finitely many arities with no circuit in the class
  are not enough. `MCSPHardOn.mono` lets us restrict the class further. By `mcspHardOn_all_iff`
  the unrestricted case is `MCSPHardAtCutoff`.
  It would imply P ≠ NP for our statement and Cook's (`not_PvsNP_of_mcspHardOn_all`,
  `not_CookPvsNP_of_mcspHardOn_all`).
* `eventually_threshold_pow_lt` and `mcspHardOn_of_frequently_pow` turn a power bound at
  arbitrarily large arities into the required inequality. We apply them to the caps on reused
  gates, reuse mass, cut width and hybrid reuse (`mcspHardOn_reusedGates`, `mcspHardOn_reuseMass`,
  `mcspHardOn_cutWidth`, `mcspHardOn_hybrid`). The cut-width class is empty at `m = 0`. At every
  `m ≥ 1` a formula circuit deciding the slice meets the cut-width caps with `k = 0`
  (`exists_circuit_cutWidth`).
* `InLadder` joins the last three caps. We use the same arities for all three, `m = 18612 * v`
  with `v ≥ 5` (`pow_thirteen_le_of_inLadder`, `mcspHardOn_inLadder`). This includes guessing
  up to `m / 6` reused gates (`inLadder_of_reusedGates_sixth`). The `m / 3` result stands
  separately. We give examples without reuse (`exists_circuit_inLadder`) and with reuse
  (`exists_circuit_inLadder_reused`).
* `mcspHardOn_depthOne` restates the reuse depth one bound. No reused gate feeds another.
  At most `m ^ 2` gates are reused, each read any number of times. A formula works at every
  arity (`exists_circuit_depthOne`). This file imports `PNP.ReuseDepth`, whose arities
  `m = 5859 u` and exponent `15 / 14` differ from the ladder's `m = 18612 v` and `13 / 12`.
  `PNP.ReuseDepthSharp` proves `13 / 12` for the same class, but at `m = 4800 u`, `u ≥ 4`,
  which is still not the ladder's schedule. We keep the two classes separate.
* For fixed `c` and large enough `v`, every circuit deciding the slice within the threshold lies
  outside the ladder (`not_inLadder_of_size_le`). If P = NP, one positive `c` gives such circuits
  at every arity (`exists_small_circuits_of_PvsNP`, `reuse_forced_of_PvsNP`,
  `reuse_forced_of_CookPvsNP`).
* A smallest circuit inside the ladder for arbitrarily large `v` would suffice for the open
  hypothesis and hence for P ≠ NP (`mcspHardAtCutoff_of_frequently_smallest_inLadder`,
  `not_PvsNP_of_frequently_smallest_inLadder`).

**What this does NOT prove.** There is no new lower bound here. Each circuit size inequality
restates an earlier rung. The depth-one rung gives no bound if more than `m ^ 2` gates are reused
or a reused gate feeds another. The ladder gives no bound outside its caps. Proving `MCSPHardOn` for
all circuits is exactly the open problem `MCSPHardAtCutoff`, which implies P ≠ NP. We prove
nothing about whether P equals NP.
-/

@[expose] public section

namespace PNP.ReuseLadder

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.MoreReuse PNP.LimitedReuse PNP.ReuseMass PNP.CutWidth

/-- The magnification bound at the cubic cutoff. -/
def threshold (c m : ℕ) : ℕ := 2 ^ m * c * (m + polynomialRestrictionCutoff 16 m + 1) ^ c

/-- A property of one-output De Morgan circuits on `2 ^ m` inputs for each arity `m`. -/
abbrev CircuitClass : Type := ∀ m : ℕ, Circuit signature (2 ^ m) 1 → Prop

/-- The magnification inequality for circuits in `P` at arbitrarily large arities. If at
arbitrarily large arities no circuit in `P` decides the slice, the inequality holds trivially.
Finitely many such arities are not enough. We give witnesses `exists_circuit_inLadder`,
`exists_circuit_inLadder_reused` (which reuses gates) and `exists_circuit_depthOne` to show
that the ladder and the depth-one class have circuits deciding the slice. They give no guarantee
of small size. -/
def MCSPHardOn (P : CircuitClass) : Prop :=
  ∀ c > 0, ∃ᶠ m in atTop, ∀ C : Circuit signature (2 ^ m) 1,
    C.Computes interpretation (single (M m)) → P m C → threshold c m < C.size

/-- Arbitrarily large arities, said with a lower bound on the arity. -/
theorem mcspHardOn_iff_forall_exists_ge {P : CircuitClass} :
    MCSPHardOn P ↔ ∀ c > 0, ∀ n, ∃ m ≥ n, ∀ C : Circuit signature (2 ^ m) 1,
      C.Computes interpretation (single (M m)) → P m C → threshold c m < C.size := by
  simp only [MCSPHardOn, frequently_atTop]

-- The threshold is at least `c`.
private theorem le_threshold (c m : ℕ) : c ≤ threshold c m := by
  unfold threshold
  calc
    c ≤ 2 ^ m * c := Nat.le_mul_of_pos_left c (by positivity)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)

-- The threshold grows with `c`.
private theorem threshold_le_threshold {c d : ℕ} (h : c ≤ d) (m : ℕ) :
    threshold c m ≤ threshold d m := by
  unfold threshold
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h) (Nat.pow_le_pow_right (by omega) h)

-- Finitely many slices lie below any arity, so their complexities have a common bound.
private theorem exists_complexity_bound (n : ℕ) :
    ∃ K, ∀ m < n, complexity interpretation (single (M m)) ≤ K := by
  let f (m : ℕ) := complexity interpretation (single (M m))
  exact ⟨(Finset.range n).sup f,
    fun _ hm => Finset.le_sup (f := f) (Finset.mem_range.mpr hm)⟩

/-- The least number of gates is attained. The threshold grows with `c` while the slices
below any fixed arity have bounded complexity. So asking for the bound on every circuit at
arbitrarily large arities is exactly the fixed-cutoff hypothesis, which asks for one arity
per `c`. -/
theorem mcspHardOn_all_iff :
    MCSPHardOn (fun _ _ => True) ↔ PNP.Conditional.MCSPHardAtCutoff := by
  constructor
  · intro h c hc
    obtain ⟨m, hm⟩ := (h c hc).exists
    obtain ⟨C, hC, hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
      (f := single (M m))
    exact ⟨m, (hm C hC trivial).trans_eq hs⟩
  · intro h
    refine mcspHardOn_iff_forall_exists_ge.mpr fun c hc n => ?_
    obtain ⟨K, hK⟩ := exists_complexity_bound n
    obtain ⟨m, hm⟩ := h (max c (K + 1)) (hc.trans_le (le_max_left _ _))
    have hk : K < complexity interpretation (single (M m)) :=
      (lt_max_of_lt_right (Nat.lt_succ_self K)).trans ((le_threshold _ m).trans_lt hm)
    refine ⟨m, le_of_not_gt fun hmn => hk.not_ge (hK m hmn), fun C hC _ => ?_⟩
    exact (threshold_le_threshold (le_max_left c (K + 1)) m).trans_lt
      (hm.trans_le (complexity_le_of_computes C hC))

/-- A bound on a class holds on every subclass. -/
theorem MCSPHardOn.mono {P Q : CircuitClass} (h : ∀ m C, P m C → Q m C) :
    MCSPHardOn Q → MCSPHardOn P := by
  intro hQ c hc
  exact (hQ c hc).mono fun m hm C hC hP => hm C hC (h m C hP)

/-- The bound for every circuit, with no cap, would imply P ≠ NP for our statement. -/
theorem not_PvsNP_of_mcspHardOn_all : MCSPHardOn (fun _ _ => True) → ¬ PvsNP :=
  fun h => Conditional.not_PvsNP_of_MCSPHardAtCutoff (mcspHardOn_all_iff.mp h)

/-- The same implication for Cook's statement. -/
theorem not_CookPvsNP_of_mcspHardOn_all : MCSPHardOn (fun _ _ => True) → ¬ Cook.PvsNP :=
  fun h => Conditional.not_CookPvsNP_of_MCSPHardAtCutoff (mcspHardOn_all_iff.mp h)

/-! ## From powers to the magnification bound -/

/-- After taking the `b`th power, the factor beyond `N ^ b` is polynomial in `m`.
Eventually even one more factor of `N = 2 ^ m` beats it. -/
theorem eventually_threshold_pow_lt {a b : ℕ} (hab : b < a) (c : ℕ) :
    ∀ᶠ m : ℕ in atTop, threshold c m ^ b < (2 ^ m : ℕ) ^ a := by
  let p (m : ℕ) := c * (m + polynomialRestrictionCutoff 16 m + 1) ^ c
  have hp : PolynomiallyBounded fun m => p m ^ b + 1 := by
    dsimp [p, polynomialRestrictionCutoff]
    fun_prop
  obtain ⟨d, hd⟩ := hp
  have hexp := Asymptotics.isLittleO_iff_nat_mul_le.mp
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) d (show (1 : ℝ) < 2 by norm_num)) 1
  filter_upwards [hd, hexp] with m hm he
  have hpow : m ^ d ≤ 2 ^ m := by exact_mod_cast (by simpa using he : (m : ℝ) ^ d ≤ 2 ^ m)
  have h : p m ^ b < 2 ^ m := Nat.lt_of_succ_le (hm.trans hpow)
  calc
    threshold c m ^ b = (2 ^ m) ^ b * p m ^ b := by rw [threshold, mul_assoc, mul_pow]
    _ < (2 ^ m) ^ b * 2 ^ m := Nat.mul_lt_mul_of_pos_left h (by positivity)
    _ = (2 ^ m) ^ (b + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) hab

/-- A fixed power gap at arbitrarily large arities suffices for the class. -/
theorem mcspHardOn_of_frequently_pow {a b : ℕ} (hab : b < a) {P : CircuitClass}
    (h : ∃ᶠ m in atTop, ∀ C : Circuit signature (2 ^ m) 1,
      C.Computes interpretation (single (M m)) → P m C → (2 ^ m) ^ a ≤ C.size ^ b) :
    MCSPHardOn P := by
  intro c _
  refine (h.and_eventually (eventually_threshold_pow_lt hab c)).mono ?_
  rintro m ⟨hm, ht⟩ C hC hP
  exact lt_of_pow_lt_pow_left₀ b (Nat.zero_le _) (ht.trans_le (hm C hC hP))

/-- Guess and check up to `m / 3` reused gates. -/
theorem mcspHardOn_reusedGates : MCSPHardOn (fun m C => 3 * (reusedGates C).card ≤ m) :=
  mcspHardOn_of_frequently_pow (by decide : 99 < 100) pow_hundred_le_of_reusedGates_third

/-- Limit the number of reused gates plus all their reads. -/
theorem mcspHardOn_reuseMass :
    MCSPHardOn (fun m C => (reusedGates C).card + reusedFanOut C ≤ 2 ^ (300 * (m / 396) - 7)) :=
  mcspHardOn_of_frequently_pow (by decide : 12 < 13) frequently_pow_thirteen_le_of_reuseMass

/-- Limit how many distinct reused values each piece reads and how many gates are reused.
At every `m ≥ 1` a formula circuit deciding the slice works with `k = 0` since `2 ^ 0 ≤ m`
(`exists_circuit_cutWidth`).
It reuses no gate, so every `cutSources` is empty and the second clause of `CutWidthLE` is vacuous.
At `m = 0` the class is empty, but `MCSPHardOn` asks for arbitrarily large arities. -/
theorem mcspHardOn_cutWidth :
    MCSPHardOn (fun m C => ∃ k,
      CutWidthLE C k ∧ (reusedGates C).card ≤ m ^ 2 ∧ 2 ^ k ≤ m) := by
  apply mcspHardOn_of_frequently_pow (by decide : 12 < 13)
  refine frequently_pow_thirteen_le_of_cutWidth.mono ?_
  rintro m hm C hC ⟨k, hw, hb, hk⟩
  exact hm k C hC hw hb hk

/-- At every `m ≥ 1` a formula gives a circuit within the cut-width caps with `k = 0`. -/
theorem exists_circuit_cutWidth (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : Circuit signature (2 ^ m) 1, C.Computes interpretation (single (M m)) ∧
      ∃ k, CutWidthLE C k ∧ (reusedGates C).card ≤ m ^ 2 ∧ 2 ^ k ≤ m := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (M m)
  have key : ∀ w, cutSources F.toCircuit w = ∅ := by
    intro w
    induction w using F.toCircuit.program.wire_induction with
    | input i => exact cutSources_input _ i
    | gate g ih =>
      rw [cutSources_gate]
      simp only [reusedGates_toCircuit, Finset.notMem_empty, ↓reduceIte, ih]
      ext; simp
  refine ⟨F.toCircuit, hF.toCircuit, 0, ⟨by simp [key], by simp [reusedGates_toCircuit]⟩,
    by simp [reusedGates_toCircuit], by simpa⟩

/-- Guess the heavy reused gates and limit the remaining reuse mass. -/
theorem mcspHardOn_hybrid :
    MCSPHardOn (fun m C => ∃ H ⊆ reusedGates C,
      6 * H.card ≤ m ∧ 128 * lightMass C H ≤ 2 ^ (86 * (m / 564))) := by
  apply mcspHardOn_of_frequently_pow (by decide : 12 < 13)
  refine frequently_pow_thirteen_hybrid.mono ?_
  rintro m hm C hC ⟨H, hH, hh, hl⟩
  exact hm C hC H hH hh hl

/-! ## Reuse depth one -/

section

open PNP.ReuseDepth

/-- At reuse depth one no reused gate feeds another, even through other gates. We allow at
most `m ^ 2` reused gates, each read any number of times. Such a circuit with `S` gates deciding
the slice has `N ^ 15 ≤ S ^ 14` at `m = 5859 u`, `u ≥ 1` (`PNP.ReuseDepth.pow_fifteen_depthOne`).
The circuit of `PNP.ReuseDepth.exists_circuit_beyond_earlier_caps` meets these conditions
and exceeds the reused-gate, reuse-mass, cut-width and hybrid caps, so the classes differ.
It shares only constant gates and contains a formula for the slice, so the bound gives nothing
new for it, and its existence says nothing about the smallest circuits for the slice. -/
theorem mcspHardOn_depthOne :
    MCSPHardOn (fun m C => DepthOne C ∧ (reusedGates C).card ≤ m ^ 2) := by
  apply mcspHardOn_of_frequently_pow (by decide : 14 < 15)
  exact frequently_pow_fifteen_depthOne.mono fun m hm C hC h => hm C hC h.1 h.2

/-- At every arity a formula gives a circuit of reuse depth one with no reused gate. -/
theorem exists_circuit_depthOne (m : ℕ) :
    ∃ C : Circuit signature (2 ^ m) 1, C.Computes interpretation (single (M m)) ∧
      DepthOne C ∧ (reusedGates C).card ≤ m ^ 2 := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (M m)
  exact ⟨F.toCircuit, hF.toCircuit, depthOne_toCircuit F, by simp [reusedGates_toCircuit]⟩

end

/-! ## Three caps at the same arities -/

/-- The ladder: the union of the reuse-mass cap, the cut-width caps and the hybrid caps. -/
def InLadder : CircuitClass := fun m C =>
  (reusedGates C).card + reusedFanOut C ≤ 2 ^ (300 * (m / 396) - 7) ∨
  (∃ k, CutWidthLE C k ∧ (reusedGates C).card ≤ m ^ 2 ∧ 2 ^ k ≤ m) ∨
  (∃ H ⊆ reusedGates C, 6 * H.card ≤ m ∧ 128 * lightMass C H ≤ 2 ^ (86 * (m / 564)))

/-- The three power bounds apply together since `18612 = 396 * 47 = 99 * 188 = 564 * 33`.
Taking `v ≥ 5` ensures that even the hybrid requirement `138 ≤ 33 * v` holds. -/
theorem pow_thirteen_le_of_inLadder (v : ℕ) (hv : 5 ≤ v)
    (C : Circuit signature (2 ^ (18612 * v)) 1)
    (hC : C.Computes interpretation (single (M (18612 * v))))
    (h : InLadder (18612 * v) C) : (2 ^ (18612 * v)) ^ 13 ≤ C.size ^ 12 := by
  rcases h with mass | width | hybrid
  · revert C
    rw [show 18612 * v = 396 * (47 * v) by omega]
    intro C hC mass
    exact pow_thirteen_le_of_reuseMass (47 * v) (by omega) C hC (by simpa using mass)
  · revert C
    rw [show 18612 * v = 99 * (188 * v) by omega]
    rintro C hC ⟨k, hw, hb, hk⟩
    exact pow_thirteen_le_of_cutWidth (188 * v) k (by omega) C hC hw hb hk
  · revert C
    rw [show 18612 * v = 564 * (33 * v) by omega]
    rintro C hC ⟨H, hH, hh, hl⟩
    refine pow_thirteen_hybrid (33 * v) (by omega) C hC H hH (by omega) ?_
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 128)
    calc
      _ ≤ 2 ^ (86 * (33 * v)) := by simpa using hl
      _ = 128 * 2 ^ (86 * (33 * v) - 7) := by
        change _ = 2 ^ 7 * 2 ^ _
        rw [← pow_add]
        congr 1
        omega

/-- For each `c > 0` the arities `m = 18612 v` with large enough `v` work for all three caps. -/
theorem mcspHardOn_inLadder : MCSPHardOn InLadder := by
  apply mcspHardOn_of_frequently_pow (by decide : 12 < 13)
  apply frequently_atTop.2
  intro n
  exact ⟨18612 * (n + 5), by omega, pow_thirteen_le_of_inLadder (n + 5) (by omega)⟩

/-- Guessing every reused gate leaves no light mass, so the ladder covers guess and check
up to `m / 6` reused gates. -/
theorem inLadder_of_reusedGates_sixth {m : ℕ} (C : Circuit signature (2 ^ m) 1)
    (h : 6 * (reusedGates C).card ≤ m) : InLadder m C :=
  Or.inr (Or.inr ⟨reusedGates C, Finset.Subset.rfl, h, by simp [lightMass]⟩)

/-- At every arity a formula gives a circuit in the ladder. -/
theorem exists_circuit_inLadder (m : ℕ) :
    ∃ C : Circuit signature (2 ^ m) 1, C.Computes interpretation (single (M m)) ∧
      InLadder m C := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (M m)
  exact ⟨F.toCircuit, hF.toCircuit,
    inLadder_of_reusedGates_sixth _ (by simp [reusedGates_toCircuit])⟩

/-- The ladder also contains circuits that reuse gates. The width-one witness pads a formula,
so its existence says nothing about the size of a smallest circuit. -/
theorem exists_circuit_inLadder_reused (v : ℕ) (hv : 5 ≤ v) :
    ∃ C : Circuit signature (2 ^ (18612 * v)) 1,
      C.Computes interpretation (single (M (18612 * v))) ∧ InLadder (18612 * v) C ∧
        1 ≤ (reusedGates C).card := by
  rw [show 18612 * v = 99 * (188 * v) by omega]
  obtain ⟨C, hC, heq, hw, _⟩ := exists_circuit_cutWidth_one (188 * v) (by omega)
  refine ⟨C, hC, Or.inr (Or.inl ⟨1, hw, heq.le, by omega⟩), ?_⟩
  rw [heq]
  exact (show 1 ≤ 99 * (188 * v) by omega).trans (Nat.le_self_pow (by decide) _)

/-! ## What P = NP would force -/

/-- For fixed `c` and large enough `v`, every circuit deciding the slice within the threshold
is outside the ladder. This holds even if there are no such circuits. -/
theorem not_inLadder_of_size_le (c : ℕ) :
    ∀ᶠ v in atTop, ∀ C : Circuit signature (2 ^ (18612 * v)) 1,
      C.Computes interpretation (single (M (18612 * v))) →
        C.size ≤ threshold c (18612 * v) → ¬ InLadder (18612 * v) C := by
  have grow : Tendsto (fun v : ℕ => 18612 * v) atTop atTop :=
    tendsto_atTop_mono (fun v => Nat.le_mul_of_pos_left v (by decide)) tendsto_id
  have ht := grow.eventually (eventually_threshold_pow_lt (by decide : 12 < 13) c)
  filter_upwards [eventually_ge_atTop 5, ht] with v hv h C hC hs hl
  exact h.not_ge ((pow_thirteen_le_of_inLadder v hv C hC hl).trans (Nat.pow_le_pow_left hs 12))

/-- If P = NP, one positive `c` gives a size bound for a circuit at every arity. -/
theorem exists_small_circuits_of_PvsNP (h : PvsNP) :
    ∃ c > 0, ∀ m : ℕ, ∃ C : Circuit signature (2 ^ m) 1,
      C.Computes interpretation (single (M m)) ∧ C.size ≤ threshold c m := by
  have hn : ¬ Conditional.MCSPHardAtCutoff :=
    fun hard => Conditional.not_PvsNP_of_MCSPHardAtCutoff hard h
  unfold Conditional.MCSPHardAtCutoff at hn
  push Not at hn
  obtain ⟨c, hc, hsize⟩ := hn
  refine ⟨c, hc, fun m => ?_⟩
  obtain ⟨C, hC, hs⟩ := exists_computes_size_eq_complexity (I := interpretation)
    (f := single (M m))
  exact ⟨C, hC, hs.trans_le (hsize m)⟩

/-- If P = NP, small circuits exist and all of them fall outside the ladder for large `v`. -/
theorem reuse_forced_of_PvsNP (h : PvsNP) :
    ∃ c > 0, ∀ᶠ v in atTop,
      (∃ C : Circuit signature (2 ^ (18612 * v)) 1,
        C.Computes interpretation (single (M (18612 * v))) ∧
          C.size ≤ threshold c (18612 * v)) ∧
      ∀ C : Circuit signature (2 ^ (18612 * v)) 1,
        C.Computes interpretation (single (M (18612 * v))) →
          C.size ≤ threshold c (18612 * v) → ¬ InLadder (18612 * v) C := by
  obtain ⟨c, hc, hs⟩ := exists_small_circuits_of_PvsNP h
  exact ⟨c, hc, (not_inLadder_of_size_le c).mono fun v hv => ⟨hs (18612 * v), hv⟩⟩

/-- The same consequence of Cook's P = NP. -/
theorem reuse_forced_of_CookPvsNP (h : Cook.PvsNP) :
    ∃ c > 0, ∀ᶠ v in atTop,
      (∃ C : Circuit signature (2 ^ (18612 * v)) 1,
        C.Computes interpretation (single (M (18612 * v))) ∧
          C.size ≤ threshold c (18612 * v)) ∧
      ∀ C : Circuit signature (2 ^ (18612 * v)) 1,
        C.Computes interpretation (single (M (18612 * v))) →
          C.size ≤ threshold c (18612 * v) → ¬ InLadder (18612 * v) C :=
  reuse_forced_of_PvsNP (Cook.PvsNP_iff.mpr h)

/-! ## What would suffice -/

/-- A smallest circuit inside the ladder at arbitrarily large common arities would suffice
for the fixed-cutoff hypothesis. We do not know whether a smallest circuit for these slices
can ever be chosen inside the ladder at large arities. By `reuse_forced_of_PvsNP`, if P = NP
then for every sufficiently large `v` no smallest circuit can lie inside the ladder. -/
theorem mcspHardAtCutoff_of_frequently_smallest_inLadder
    (h : ∃ᶠ v in atTop, ∃ C : Circuit signature (2 ^ (18612 * v)) 1,
      C.Computes interpretation (single (M (18612 * v))) ∧
      (∀ C' : Circuit signature (2 ^ (18612 * v)) 1,
        C'.Computes interpretation (single (M (18612 * v))) → C.size ≤ C'.size) ∧
      InLadder (18612 * v) C) : PNP.Conditional.MCSPHardAtCutoff := by
  apply mcspHardOn_all_iff.mp
  refine mcspHardOn_iff_forall_exists_ge.mpr fun c _ n => ?_
  obtain ⟨v, hn, ⟨C, hC, hmin, hl⟩, hv⟩ :=
    frequently_atTop.mp (h.and_eventually (not_inLadder_of_size_le c)) n
  have ht : threshold c (18612 * v) < C.size := lt_of_not_ge fun hs => hv C hC hs hl
  exact ⟨18612 * v, by omega, fun C' hC' _ => ht.trans_le (hmin C' hC')⟩

/-- A smallest circuit in the ladder at arbitrarily large common arities would imply P ≠ NP.
We do not know whether such a choice is possible. If P = NP, `reuse_forced_of_PvsNP` rules
it out for every sufficiently large `v`. -/
theorem not_PvsNP_of_frequently_smallest_inLadder
    (h : ∃ᶠ v in atTop, ∃ C : Circuit signature (2 ^ (18612 * v)) 1,
      C.Computes interpretation (single (M (18612 * v))) ∧
      (∀ C' : Circuit signature (2 ^ (18612 * v)) 1,
        C'.Computes interpretation (single (M (18612 * v))) → C.size ≤ C'.size) ∧
      InLadder (18612 * v) C) : ¬ PvsNP :=
  Conditional.not_PvsNP_of_MCSPHardAtCutoff
    (mcspHardAtCutoff_of_frequently_smallest_inLadder h)

end PNP.ReuseLadder
