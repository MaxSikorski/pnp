/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseMass
import PNP.MoreReuse.LineReads
import PNP.ReuseMass.Chain

/-!
# A long chain with one cut value per formula

The first chain reads the original output at every step. The second reads the current output
twice. Only the second chain can have more than one earlier reused gate, and its lines have
identical arguments.
-/

namespace PNP.CutWidth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse PNP.ReuseMass
open PNP.MoreReuse

variable {n : ℕ}

/-- A sufficient wiring condition for width one. Each line either repeats one wire or has
at most one reused gate before it in the program. -/
@[expose] public def OneSourceWiring (c : Circuit signature n 1) : Prop :=
  ∀ g, (∀ a b, (c.program.lines g).wires a = (c.program.lines g).wires b) ∨
    ∀ i ∈ reusedGates c, i < g → ∀ j ∈ reusedGates c, j < g → i = j

-- Doubling the last output promotes it to the cut. No old line has that gate before it.
private theorem wiring_step {c : Circuit signature n 1} (hw : OneSourceWiring c)
    {z : Fin c.size} (hout : c.outputs 0 = .gate z) (hmax : ∀ i, i ≤ z) :
    OneSourceWiring (andWith c z) := by
  intro g
  change Fin (c.size + 1) at g
  induction g using Fin.lastCases with
  | last =>
    left
    change ∀ a b, ((c.program.gate (andLine c z)).lines (Fin.last c.size)).wires a =
      ((c.program.gate (andLine c z)).lines (Fin.last c.size)).wires b
    rw [Program.lines_gate_last]
    have hpair (a : Fin 2) : (andInputs c z).outputs a = .gate z := by
      fin_cases a
      · exact hout
      · rfl
    intro a b
    exact congrArg (fun w : Wire n c.size => (w.castAdd 0).castSucc)
      ((hpair a).trans (hpair b).symm)
  | cast g =>
    rcases hw g with h | h
    · left
      change ∀ a b, ((c.program.gate (andLine c z)).lines g.castSucc).wires a =
        ((c.program.gate (andLine c z)).lines g.castSucc).wires b
      rw [Program.lines_gate_castSucc]
      exact fun a b => congrArg Wire.castSucc (h a b)
    · right
      have old (i : Fin (c.size + 1)) (hi : i ∈ reusedGates (andWith c z)) (hl : i < g.castSucc) :
          ∃ j ∈ reusedGates c, j < g ∧ i = j.castSucc := by
        induction i using Fin.lastCases with
        | last => exact ((Fin.le_last _).not_gt hl).elim
        | cast j =>
          have hj := Fin.castSucc_lt_castSucc_iff.mp hl
          have hjz : z ≠ j := (hj.trans_le (hmax g)).ne'
          have hr := (Finset.mem_filter.mp hi).2
          simp only [readCount_andWith_castSucc, hjz, ite_false, Nat.add_zero] at hr
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hj, rfl⟩
      intro i hi hil j hj hjl
      obtain ⟨a, ha, hal, rfl⟩ := old i hi hil
      obtain ⟨b, hb, hbl, rfl⟩ := old j hj hjl
      exact congrArg Fin.castSucc (h a ha hal b hb hbl)

/-- Start from a formula for `f` that ends in a double negation `z`. Append `N` ANDs that each
read `z`, then `k` ANDs that each read the previous output twice. The statement keeps three
facts: exactly `k + 1` reused gates (`z` and the `k` gates the second chain reads twice), the
wiring `OneSourceWiring`, and reuse mass at least `N` (in the construction `z` alone has
`N + 1` reads). Here `k` counts doubling ANDs; it is not the cut width. -/
public theorem exists_padded_chain (f : BooleanFunction n) (N k : ℕ) (hN : 0 < N) :
    ∃ c : Circuit signature n 1, c.Computes interpretation (single f) ∧
      (reusedGates c).card = k + 1 ∧ OneSourceWiring c ∧ N ≤ reusedFanOut c := by
  have base (c : Circuit signature n 1) (hc : (reusedGates c).card = 1) : OneSourceWiring c :=
    fun _ => Or.inr fun i hi _ j hj _ => Finset.card_le_one.mp hc.le i hi j hj
  obtain ⟨c, hc, hcard, hw, z, hz, hr, _⟩ :=
    exists_chain f 0 N k hN OneSourceWiring base wiring_step
  refine ⟨c, hc, by simpa only [Nat.zero_add] using hcard, hw, ?_⟩
  calc
    N ≤ readCount c (.gate z) := by omega
    _ ≤ reusedFanOut c := Finset.single_le_sum (f := fun g => readCount c (.gate g))
      (fun _ _ => Nat.zero_le _) hz

end PNP.CutWidth
