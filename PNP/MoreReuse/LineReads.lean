/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse

/-! # Read counts when appending a gate to a circuit -/

namespace PNP.MoreReuse

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse

/-- The number of argument slots in one line that read `w`. -/
private def lineReads {n s : ℕ} (line : Line signature n s) (w : Wire n s) : ℕ :=
  (Finset.univ.filter fun a => line.wires a = w).card

/-- Composing with a single gate leaves exactly one read of the new gate. -/
public theorem readCount_oneGate_comp_last {n k : ℕ} (c : Circuit signature n k)
    (op : Boolean.Op) (args : Fin (signature.Arity op) → Fin k) :
    readCount ((Circuit.oneGate op args).comp c) (.gate (Fin.last c.size)) = 1 := by
  let line : Line signature n c.size := ⟨op, fun a => (c.outputs (args a)).castAdd 0⟩
  have hlast (w : Wire n c.size) : w.castSucc ≠ .gate (Fin.last c.size) := by
    cases w <;> simp
  change (∑ g, lineReads ((c.program.gate line).lines g) (.gate (Fin.last c.size))) +
    (Finset.univ.filter fun _ : Fin 1 => Wire.gate (Fin.last c.size) =
      Wire.gate (Fin.last c.size)).card = 1
  simp only [Fin.sum_univ_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last]
  simp [lineReads, hlast]

variable {n : ℕ}

/-- The output and gate `z` supply the two inputs of the next AND. -/
@[expose] public def andInputs (c : Circuit signature n 1) (z : Fin c.size) :
    Circuit signature n 2 :=
  ⟨c.program, ![c.outputs 0, .gate z]⟩

/-- Append an AND of the current output and gate `z`. -/
@[expose] public def andWith (c : Circuit signature n 1) (z : Fin c.size) : Circuit signature n 1 :=
  (Circuit.oneGate (σ := signature) (n := 2) Boolean.Op.and id).comp (andInputs c z)

/-- The line appended by `andWith`. -/
@[expose] public def andLine (c : Circuit signature n 1) (z : Fin c.size) :
    Line signature n c.size :=
  ⟨Boolean.Op.and, fun a => ((andInputs c z).outputs a).castAdd 0⟩

/-- Appending the AND preserves the function when `z` computes it too. -/
public theorem computes_andWith {c : Circuit signature n 1} {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) (z : Fin c.size)
    (hz : ∀ x, c.program.trace interpretation x (.gate z) = f x) :
    (andWith c z).Computes interpretation (single f) := by
  intro x
  funext o
  rw [andWith, Circuit.eval_comp, Circuit.eval_oneGate]
  change (c.eval interpretation x 0 && c.program.trace interpretation x (.gate z)) = f x
  rw [hc x, hz x]
  exact Bool.and_self _

/-- Only the output reads the new AND gate. -/
public theorem readCount_andWith_last (c : Circuit signature n 1) (z : Fin c.size) :
    readCount (andWith c z) (.gate (Fin.last c.size)) = 1 :=
  readCount_oneGate_comp_last (andInputs c z) Boolean.Op.and id

/-- Each old gate keeps its read count, plus one if it is `z`. -/
public theorem readCount_andWith_castSucc (c : Circuit signature n 1) (z g : Fin c.size) :
    readCount (andWith c z) (.gate g.castSucc) =
      readCount c (.gate g) + (if z = g then 1 else 0) := by
  have hcast (w : Wire n c.size) : w.castSucc = (Wire.gate g).castSucc ↔ w = .gate g := by
    cases w <;> simp
  have hmap (l : Line signature n c.size) :
      lineReads (l.mapWires Wire.Renaming.castSucc) (Wire.gate g).castSucc =
        lineReads l (.gate g) := by
    unfold lineReads
    apply congrArg Finset.card
    exact Finset.filter_congr
      (p := fun a : Fin (signature.Arity l.op) => (l.wires a).castSucc = (Wire.gate g).castSucc)
      (q := fun a : Fin (signature.Arity l.op) => l.wires a = .gate g)
      (fun a _ => hcast (l.wires a))
  have hnew : (Wire.gate (Fin.last c.size) : Wire n (c.size + 1)) ≠ .gate g.castSucc := by
    simpa only [Wire.gate.injEq, ne_eq] using (Fin.castSucc_ne_last g).symm
  change (∑ j, lineReads ((c.program.gate (andLine c z)).lines j) (Wire.gate g).castSucc) +
    (Finset.univ.filter fun _ : Fin 1 => Wire.gate (Fin.last c.size) =
      Wire.gate g.castSucc).card = _
  simp only [Fin.sum_univ_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last, hmap]
  have hout : (c.outputs 0).castAdd 0 = c.outputs 0 := by cases c.outputs 0 <;> rfl
  simp only [lineReads, readCount, hnew, Finset.filter_false, Finset.card_empty, Nat.add_zero,
    Finset.card_filter, Fin.sum_univ_one]
  change _ + (∑ a : Fin 2, if ((andInputs c z).outputs a).castAdd 0 = .gate g then 1 else 0) = _
  rw [Fin.sum_univ_two, ← Nat.add_assoc]
  change _ + (if (c.outputs 0).castAdd 0 = .gate g then 1 else 0) +
    (if (Wire.gate z : Wire n c.size) = .gate g then 1 else 0) = _
  simp only [hout, Wire.gate.injEq]

/-- The reused count rises exactly when `z` previously had one read. -/
public theorem card_reusedGates_andWith (c : Circuit signature n 1) (z : Fin c.size) :
    (reusedGates (andWith c z)).card =
      (reusedGates c).card + if readCount c (.gate z) = 1 then 1 else 0 := by
  simp only [reusedGates, Finset.card_filter]
  change (∑ g : Fin (c.size + 1), if 2 ≤ readCount (andWith c z) (.gate g) then 1 else 0) = _
  rw [Fin.sum_univ_castSucc]
  simp only [readCount_andWith_last, Nat.reduceLeDiff, ite_false, Nat.add_zero]
  calc
    _ = ∑ g : Fin c.size, ((if 2 ≤ readCount c (.gate g) then 1 else 0) +
        (if z = g then (if readCount c (.gate z) = 1 then 1 else 0) else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [readCount_andWith_castSucc]
      by_cases h : z = g
      · subst g
        simp only [ite_true]
        split_ifs <;> omega
      · simp [h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- Pad a formula for `f` with `k` ANDs that each read the previous output twice: the result
computes `f`, has exactly `k` reused gates, reads each gate at most twice, and its output is its
last gate, read once. -/
public theorem exists_double_chain (f : BooleanFunction n) (k : ℕ) :
    ∃ c : Circuit signature n 1, c.Computes interpretation (single f) ∧
      (reusedGates c).card = k ∧ (∀ g, readCount c (.gate g) ≤ 2) ∧
      ∃ g, c.outputs 0 = .gate g ∧ readCount c (.gate g) = 1 ∧ ∀ i, i ≤ g := by
  obtain ⟨F, hF⟩ := Formula.exists_computes f
  let G : Formula signature n := .gate Boolean.Op.not (fun _ => .gate Boolean.Op.not (fun _ => F))
  have hG : G.Computes interpretation f := by
    intro x
    change (!!(F.eval interpretation x)) = f x
    simpa only [Bool.not_not] using hF x
  induction k with
  | zero =>
    refine ⟨G.toCircuit, hG.toCircuit, by simp [reusedGates_toCircuit], ?_,
      _, rfl, readCount_oneGate_comp_last _ Boolean.Op.not id, Fin.le_last⟩
    intro g
    by_contra! h
    have hg : g ∈ reusedGates G.toCircuit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩
    simp [reusedGates_toCircuit] at hg
  | succ k ih =>
    obtain ⟨c, hc, hcard, hmax, g, hout, hread, _⟩ := ih
    have hv (x) : c.program.trace interpretation x (.gate g) = f x := by
      rw [← hout]
      exact congrFun (hc x) 0
    refine ⟨andWith c g, computes_andWith hc g hv, ?_, ?_,
      Fin.last c.size, rfl, readCount_andWith_last c g, Fin.le_last⟩
    · rw [card_reusedGates_andWith, hcard, ite_eq_left hread]
    · refine Fin.lastCases (n := c.size) ((readCount_andWith_last c g).le.trans (by decide)) ?_
      intro v
      rw [readCount_andWith_castSucc]
      by_cases hv : g = v
      · subst v
        simp [hread]
      · simpa [hv] using hmax v

end PNP.MoreReuse
