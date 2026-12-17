/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Conditional
public import CslibFrontier.Computability.Circuit.Formula
import PNP.LimitedReuse.GuessCheck

/-!
# Limited reuse: De Morgan circuits that reuse few gates are nearly formulas

cslib-frontier proves an unconditional `Ω(N ^ (4/3))` lower bound for De Morgan formulas deciding
MCSP at its cubic cutoff (`PNP.Conditional.formula_lower_bound_at_cutoff`, for truth tables of
length `N = 2 ^ m`). A formula never reuses a value; a circuit may read a gate's value many times.
This file measures reuse and carries the formula bound to circuits that reuse few gates.

A gate is *reused* when the circuit reads its value at least twice, counting each argument slot of
a gate and each output (`readCount`, `reusedGates`). The key lemma
(`formulaSize_le_of_reusedGates`): a single-output De Morgan circuit with `S` gates, `b` of them
reused, has a De Morgan formula with at most `2 ^ b * (2 * S + 1)` input leaves (constants are not
leaves). For each guess of the `b` reused values, check every reused gate against its guess and
evaluate the output; in both, every use of a reused gate, the output included, is replaced by its
guessed constant. Join the `2 ^ b` guesses by OR. Only the true guess passes every check: at the
first reused gate (in circuit order) whose guess is wrong, the check sees the true value. Each
reused gate is expanded once, for its own check, and a gate that is not reused is read at most
once, so for one guess every gate is copied at most once. With at most two argument slots per gate
and one output, the input leaves number at most `2 * S + 1` (one when `S = 0` and the output is an
input).

With the formula bound this gives `pow_seven_le_of_reusedGates`: for all large `m`,
a De Morgan circuit deciding the `2 ^ m`-bit slice of MCSP at the cubic cutoff, with at most `m / 6`
reused gates, has `S` gates where `(2 ^ m) ^ 7 ≤ 2 ^ 262 * (2 * S + 1) ^ 6`, an `Ω(N ^ (7/6))`
bound. The constant `2 ^ 262` is large: where the bound applies, it forces `2 * S + 1 > N` only
from `m = 263` on, and `S > N` from `m = 269`.

The cap can be met by every function: the circuit of a formula reuses no gate
(`reusedGates_toCircuit`), so the headline is not vacuous. A worked example pins the count
(`readCount_example`): a gate read in two argument slots and by the output is read three times.

Locality kill test (`PNP/Locality.lean`). The key lemma is a simulation: it turns circuits into
formulas and proves no lower bound by itself. The same guess-and-check works for gates of any kind,
oracle gates included, with the leaf budget counted in argument slots (a gate that reads `k` wires
can cost `k` leaves) instead of `2 * S + 1`. The lower bound comes from cslib-frontier's formula
bound, which counts De Morgan leaves (Subbotovskaya shrinkage). The oracle circuits behind
`PNP.Locality.not_MCSPHardLocal` are cslib-frontier's merge tree
(`Cslib.MCSP.MergeTree.mmwCircuit`). Its root node computes one bit and reads each bit of its
children once, so with zero or one merge level only a few gates (constants) are reused. For all
large `m` at the cubic cutoff the tree has at least two merge levels, and then every state-bit
gate two or more levels below the root is read by all the gates of its parent node: far more than
`m / 6` reused gates. The statement here is only for large `m`, so the test finds nothing against
it. It does say where the next rungs must change: removing the cap means handling heavy reuse, and
any proof of an uncapped bound must contain a step that fails for those oracle circuits.

This is a lower bound for circuits with few reused gates. It is not
`PNP.Conditional.MCSPHard`, which needs every circuit and is open, and it says nothing about
whether P equals NP.
-/

@[expose] public section

namespace PNP.LimitedReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter

universe v

section Reuse

variable {σ : Signature.{v}} {n m : ℕ}

/-- How many times the circuit `c` reads the wire `w`: the argument slots of its gates that carry
`w`, plus its outputs that carry `w`. -/
def readCount (c : Circuit σ n m) (w : Wire n c.size) : ℕ :=
  (∑ g : Fin c.size, (Finset.univ.filter fun a => (c.program.lines g).wires a = w).card) +
    (Finset.univ.filter fun o => c.outputs o = w).card

/-- The gates of `c` whose value is read at least twice. -/
def reusedGates (c : Circuit σ n m) : Finset (Fin c.size) :=
  Finset.univ.filter fun g => 2 ≤ readCount c (.gate g)

-- Give each wire a weight and add the weights at every argument slot.
private def lineWeight {s : ℕ} (line : Line σ n s) (weight : Wire n s → ℕ) : ℕ :=
  ∑ a, weight (line.wires a)

private def slotWeight {s : ℕ} (p : Program σ n s) (weight : Wire n s → ℕ) : ℕ :=
  ∑ g, lineWeight (p.lines g) weight

private theorem slotWeight_gate {s : ℕ} (p : Program σ n s) (line : Line σ n s)
    (weight : Wire n (s + 1) → ℕ) :
    slotWeight (p.gate line) weight = slotWeight p (weight ∘ Wire.castSucc) +
      ∑ a, weight (line.wires a).castSucc := by
  unfold slotWeight
  rw [Fin.sum_univ_castSucc]
  simp only [Program.lines_gate_castSucc, Program.lines_gate_last]
  simp [lineWeight]
  rfl

private theorem slotWeight_append {s t : ℕ} (p : Program σ n s) (q : Program σ n t)
    (weight : Wire n (s + t) → ℕ) :
    slotWeight (p.append Wire.input q) weight =
      slotWeight p (weight ∘ Wire.castAdd t) +
        slotWeight q (weight ∘ Program.appendedWire Wire.input) := by
  induction q with
  | empty =>
    have h : weight ∘ Wire.castAdd 0 = weight := funext fun w => by cases w <;> rfl
    rw [Program.append, h]
    simp [slotWeight]
  | @gate t q line ih =>
    rw [Program.append, slotWeight_gate, ih, slotWeight_gate, ← Nat.add_assoc]
    have left : (weight ∘ Wire.castSucc) ∘ Wire.castAdd t = weight ∘ Wire.castAdd (t + 1) :=
      funext fun w => by cases w <;> rfl
    have right : (weight ∘ Wire.castSucc) ∘ Program.appendedWire (g₁ := s) (g₂ := t) Wire.input =
        (weight ∘ Program.appendedWire Wire.input) ∘ Wire.castSucc :=
      funext fun w => by cases w <;> rfl
    rw [left, right]
    refine congrArg₂ (· + ·) rfl ?_
    apply Finset.sum_congr rfl
    intro a _
    change weight (Program.appendedWire Wire.input (line.wires a)).castSucc =
      weight (Program.appendedWire Wire.input (line.wires a).castSucc)
    cases line.wires a <;> rfl

-- With zero weight on inputs, a circuit reads each gate once exactly when every
-- choice of weights gives the same total at its readers as at the gates themselves.
private def ReadsOnce (c : Circuit σ n m) : Prop :=
  ∀ (weight : Wire n c.size → ℕ), (∀ i, weight (.input i) = 0) →
    slotWeight c.program weight + (∑ o, weight (c.outputs o)) = ∑ g, weight (.gate g)

private theorem readsOnce_wiring (f : Fin m → Fin n) : ReadsOnce (Circuit.wiring σ f) := by
  intro weight hi
  change Wire n 0 → ℕ at weight
  change 0 + (∑ o, weight (.input (f o))) = 0
  rw [Nat.zero_add]
  exact Finset.sum_eq_zero fun o _ => hi (f o)

private theorem readsOnce_append {k : ℕ} {c : Circuit σ n m} {d : Circuit σ n k}
    (hc : ReadsOnce c) (hd : ReadsOnce d) : ReadsOnce (c.append d) := by
  intro weight hi
  change Wire n (c.size + d.size) → ℕ at weight
  have left := hc (weight ∘ Wire.castAdd d.size) hi
  have right := hd (weight ∘ Program.appendedWire Wire.input) hi
  change slotWeight (c.program.append Wire.input d.program) weight +
    (∑ o, weight (Fin.append _ _ o)) = ∑ g : Fin (c.size + d.size), weight (.gate g)
  rw [slotWeight_append, Fin.sum_univ_add (fun o => weight (Fin.append _ _ o)),
    Fin.sum_univ_add (fun g => weight (.gate g))]
  simp only [Fin.append_left, Fin.append_right, Function.comp_apply] at *
  exact (add_add_add_comm _ _ _ _).trans (congrArg₂ (· + ·) left right)

private theorem readsOnce_pi {k : ℕ} (cs : Fin k → Circuit σ n 1)
    (h : ∀ j, ReadsOnce (cs j)) : ReadsOnce (Circuit.pi cs) := by
  induction k with
  | zero => exact readsOnce_wiring _
  | succ k ih =>
    exact readsOnce_append (ih _ fun j => h j.castSucc) (h (Fin.last k))

private theorem readsOnce_top (op : σ.Op) {c : Circuit σ n (σ.Arity op)}
    (hc : ReadsOnce c) : ReadsOnce ((Circuit.oneGate op id).comp c) := by
  intro weight hi
  change Wire n (c.size + 1) → ℕ at weight
  have h := hc (weight ∘ Wire.castSucc) hi
  change slotWeight (c.program.gate _) weight + (∑ _ : Fin 1, weight (.gate (Fin.last c.size))) =
    ∑ g : Fin (c.size + 1), weight (.gate g)
  rw [slotWeight_gate, Fin.sum_univ_one, Fin.sum_univ_castSucc (fun g => weight (.gate g))]
  refine congrArg (· + weight (.gate (Fin.last c.size))) (Eq.trans ?_ h)
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro a _
  change weight ((c.outputs a).castAdd 0).castSucc = weight (c.outputs a).castSucc
  cases c.outputs a <;> rfl

/-- The circuit of a formula reuses no gate: every gate's value is read exactly once. -/
theorem reusedGates_toCircuit (F : Formula σ n) : reusedGates F.toCircuit = ∅ := by
  have h : ReadsOnce F.toCircuit := by
    induction F with
    | input i => exact readsOnce_wiring _
    | gate op args ih => exact readsOnce_top op (readsOnce_pi _ ih)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro g hg
  have one := h (fun w => if w = .gate g then 1 else 0) (by simp)
  have count : readCount F.toCircuit (.gate g) = 1 := by
    simpa only [readCount, Finset.card_filter, slotWeight, lineWeight, Wire.gate.injEq,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using one
  have := (Finset.mem_filter.mp hg).2
  omega

end Reuse

/-- A worked example of the count: one input; gate 0 computes `¬x₀`; gate 1 reads gate 0 in both of
its argument slots (`¬x₀ ∧ ¬x₀`); the output is gate 0. -/
def exampleCircuit : Circuit signature 1 1 where
  size := 2
  program := (Program.empty.gate ⟨Boolean.Op.not, ![Wire.input 0]⟩).gate
    ⟨Boolean.Op.and, ![Wire.gate 0, Wire.gate 0]⟩
  outputs := ![Wire.gate 0]

/-- In the worked example, gate 0 is read three times (two argument slots and the output) and
gate 1 is never read, so gate 0 is the one reused gate. -/
theorem readCount_example :
    readCount exampleCircuit (.gate ⟨0, by decide⟩) = 3 ∧
      readCount exampleCircuit (.gate ⟨1, by decide⟩) = 0 ∧
      reusedGates exampleCircuit = {⟨0, by decide⟩} := by
  decide

/-- **Guess and check**, the key lemma. A single-output De Morgan circuit with `S` gates, `b` of
them reused, computes a function whose formula size is at most `2 ^ b * (2 * S + 1)`. -/
theorem formulaSize_le_of_reusedGates {n : ℕ} {f : BooleanFunction n}
    {c : Circuit signature n 1} (hc : c.Computes interpretation (single f)) :
    formulaSize f ≤ 2 ^ (reusedGates c).card * (2 * c.size + 1) := by
  apply GuessCheck.bound c (reusedGates c) hc
  intro g hg
  have h : readCount c (.gate g) < 2 := by simpa [reusedGates] using hg
  simpa only [readCount, Finset.card_filter, Fin.sum_univ_one] using Nat.le_of_lt_succ h

/-- The arithmetic of limited reuse: from `N ^ 4 ≤ 2 ^ 131 * L ^ 3`, `L ≤ 2 ^ b * T` and
`2 ^ (6 * b) ≤ N` with `N > 0`, get `N ^ 7 ≤ 2 ^ 262 * T ^ 6`. -/
theorem pow_seven_le_of_bounds {N L b T : ℕ} (hN : 0 < N) (h4 : N ^ 4 ≤ 2 ^ 131 * L ^ 3)
    (hL : L ≤ 2 ^ b * T) (hb : 2 ^ (6 * b) ≤ N) : N ^ 7 ≤ 2 ^ 262 * T ^ 6 := by
  have h6 : L ^ 6 ≤ N * T ^ 6 := calc
    L ^ 6 ≤ (2 ^ b * T) ^ 6 := Nat.pow_le_pow_left hL 6
    _ = 2 ^ (6 * b) * T ^ 6 := by rw [mul_pow, ← pow_mul, Nat.mul_comm b 6]
    _ ≤ N * T ^ 6 := Nat.mul_le_mul_right _ hb
  apply Nat.le_of_mul_le_mul_left _ hN
  calc
    N * N ^ 7 = (N ^ 4) ^ 2 := by ring
    _ ≤ (2 ^ 131 * L ^ 3) ^ 2 := Nat.pow_le_pow_left h4 2
    _ = 2 ^ 262 * L ^ 6 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ 2 ^ 262 * (N * T ^ 6) := Nat.mul_le_mul_left _ h6
    _ = N * (2 ^ 262 * T ^ 6) := Nat.mul_left_comm _ _ _

/-- **Limited reuse**. For all large `m`, every De Morgan circuit deciding
the `2 ^ m`-bit slice of MCSP at the cubic cutoff (`polynomialRestrictionCutoff 16`, the language
of `formula_lower_bound_at_cutoff`) in which at most `m / 6` gates are reused has `S` gates with
`(2 ^ m) ^ 7 ≤ 2 ^ 262 * (2 * S + 1) ^ 6`: an `Ω(N ^ (7/6))` lower bound for `N = 2 ^ m`. -/
theorem pow_seven_le_of_reusedGates :
    ∀ᶠ m in atTop, ∀ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation
          (single ((Cslib.GapMCSP.yesSet (polynomialRestrictionCutoff 16)).slice (2 ^ m))) →
        6 * (reusedGates c).card ≤ m →
          (2 ^ m : ℕ) ^ 7 ≤ 2 ^ 262 * (2 * c.size + 1) ^ 6 := by
  filter_upwards [PNP.Conditional.formula_lower_bound_at_cutoff] with m hm c hc hb
  exact pow_seven_le_of_bounds (by positivity) hm (formulaSize_le_of_reusedGates hc)
    (Nat.pow_le_pow_right (by norm_num) hb)

end PNP.LimitedReuse
