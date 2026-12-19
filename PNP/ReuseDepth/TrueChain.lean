/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.CutWidth
import PNP.MoreReuse.LineReads

/-!
# Padding a circuit with shared constants

We keep every shared constant in the output's cut by reading it in a chain of AND gates.
-/

namespace PNP.ReuseDepth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse
open PNP.MoreReuse PNP.CutWidth

variable {n : ℕ}

-- A new cut at a constant cannot hide any earlier cut source.
private theorem keep_source (c : Circuit signature n 1) (l : Line signature n c.size)
    (o : Fin 1 → Wire n (c.size + 1))
    (keep : ∀ g ∈ reusedGates c, g.castSucc ∈ reusedGates ⟨c.program.gate l, o⟩)
    (fresh : ∀ g ∉ reusedGates c, g.castSucc ∈ reusedGates ⟨c.program.gate l, o⟩ →
      (c.program.lines g).op = Boolean.Op.const true)
    (w : Wire n c.size) (j : Fin c.size) (hj : j ∈ cutSources c w) :
    j.castSucc ∈ cutSources ⟨c.program.gate l, o⟩ w.castSucc := by
  induction w using c.program.wire_induction with
  | input i => simp [cutSources_input] at hj
  | gate g ih =>
    rw [cutSources_gate] at hj
    change j.castSucc ∈ cutSources ⟨c.program.gate l, o⟩ (.gate g.castSucc)
    rw [cutSources_gate]
    by_cases hg : g ∈ reusedGates c
    · rw [ite_eq_left hg] at hj
      obtain rfl := Finset.mem_singleton.mp hj
      rw [ite_eq_left (keep _ hg)]
      exact Finset.mem_singleton_self _
    rw [ite_eq_right hg] at hj
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
    split
    · next hr =>
      have h := Nat.zero_lt_of_lt a.isLt
      rw [fresh g hg hr] at h
      exact (Nat.not_lt_zero _ h).elim
    · change j.castSucc ∈ Finset.univ.biUnion fun b =>
        cutSources ⟨c.program.gate l, o⟩ (((c.program.gate l).lines g.castSucc).wires b)
      rw [Program.lines_gate_castSucc]
      exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ih a ha⟩

private def Visible (c : Circuit signature n 1) : Prop :=
  ∀ g ∈ reusedGates c,
    (c.program.lines g).op = Boolean.Op.const true ∧ g ∈ cutSources c (c.outputs 0)

private def truth (c : Circuit signature n 1) : Line signature n c.size :=
  ⟨Boolean.Op.const true, Fin.elim0⟩

private abbrev addTrue (c : Circuit signature n 1) : Circuit signature n 1 :=
  ⟨c.program.gate (truth c), fun i => (c.outputs i).castSucc⟩

private def reads {s : ℕ} (l : Line signature n s) (w : Wire n s) : ℕ :=
  (Finset.univ.filter fun a => l.wires a = w).card

private theorem read_old (c : Circuit signature n 1) (g : Fin c.size) :
    readCount (addTrue c) (.gate g.castSucc) = readCount c (.gate g) := by
  have hcast (w : Wire n c.size) : w.castSucc = Wire.gate g.castSucc ↔ w = .gate g := by
    cases w <;> simp
  change (∑ j, reads ((c.program.gate (truth c)).lines j) (.gate g.castSucc)) +
    (Finset.univ.filter fun i => (c.outputs i).castSucc = Wire.gate g.castSucc).card = _
  simp only [Fin.sum_univ_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last]
  have hzero : (Finset.univ.filter fun a : Fin 0 =>
      (a.elim0 : Wire n c.size) = .gate g) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun a => a.elim0
  simp only [reads, Line.mapWires, Function.comp_apply, Wire.Renaming.castSucc_apply, hcast,
    truth, readCount]
  apply congrArg (· + _)
  exact (congrArg (_ + ·) (congrArg Finset.card hzero)).trans (Nat.add_zero _)

private theorem read_true (c : Circuit signature n 1) :
    readCount (addTrue c) (.gate (Fin.last c.size)) = 0 := by
  have hlast (w : Wire n c.size) : w.castSucc ≠ .gate (Fin.last c.size) := by
    cases w <;> simp
  change (∑ j, reads ((c.program.gate (truth c)).lines j) (.gate (Fin.last c.size))) +
    (Finset.univ.filter fun i => (c.outputs i).castSucc = Wire.gate (Fin.last c.size)).card = _
  simp only [Fin.sum_univ_castSucc, Program.lines_gate_castSucc, Program.lines_gate_last]
  simp [reads, Line.mapWires, hlast]

private theorem count_addTrue (c : Circuit signature n 1) :
    (reusedGates (addTrue c)).card = (reusedGates c).card := by
  simp only [reusedGates, Finset.card_filter]
  change (∑ g : Fin (c.size + 1), if 2 ≤ readCount (addTrue c) (.gate g) then 1 else 0) = _
  rw [Fin.sum_univ_castSucc]
  simp [read_old, read_true]

private theorem is_reused {c : Circuit signature n 1} {g : Fin c.size} :
    g ∈ reusedGates c ↔ 2 ≤ readCount c (.gate g) := by simp [reusedGates]

private theorem visible_addTrue {c : Circuit signature n 1} (h : Visible c) :
    Visible (addTrue c) := by
  have he (g : Fin c.size) : g.castSucc ∈ reusedGates (addTrue c) ↔ g ∈ reusedGates c := by
    rw [is_reused, read_old, is_reused]
  intro g
  change Fin (c.size + 1) at g
  induction g using Fin.lastCases with
  | last => rw [is_reused, read_true]; omega
  | cast g =>
    intro hg
    obtain ⟨hop, hj⟩ := h g ((he g).mp hg)
    refine ⟨?_, keep_source c (truth c) (addTrue c).outputs (fun j => (he j).mpr)
      (fun j hj hr => (hj ((he j).mp hr)).elim) _ g hj⟩
    change ((c.program.gate (truth c)).lines g.castSucc).op = _
    rw [Program.lines_gate_castSucc]
    exact hop

private theorem last_not_reused (c : Circuit signature n 1) (z : Fin c.size) :
    Fin.last c.size ∉ reusedGates (andWith c z) := by
  intro hr
  have hread := is_reused.mp hr
  rw [readCount_andWith_last] at hread
  omega

-- The new AND has just one read. Its cut includes the sources of each argument.
private theorem and_source (c : Circuit signature n 1) (z g : Fin c.size) (i : Fin 2)
    (h : g.castSucc ∈ cutSources (andWith c z) ((andInputs c z).outputs i).castSucc) :
    g.castSucc ∈ cutSources (andWith c z) ((andWith c z).outputs 0) := by
  change g.castSucc ∈ cutSources (andWith c z) (.gate (Fin.last c.size))
  -- `erw`: the gate's type is `Fin (c.size + 1)`, which matches only after unfolding `andWith`.
  erw [cutSources_gate, ite_eq_right (last_not_reused c z)]
  change g.castSucc ∈ Finset.univ.biUnion fun a =>
    cutSources (andWith c z) (((c.program.gate (andLine c z)).lines (Fin.last c.size)).wires a)
  erw [Program.lines_gate_last]
  have hout : ((andInputs c z).outputs i).castAdd 0 = (andInputs c z).outputs i := by
    cases (andInputs c z).outputs i <;> rfl
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
  change g.castSucc ∈ cutSources (andWith c z) (((andInputs c z).outputs i).castAdd 0).castSucc
  rw [hout]
  exact h

private theorem other_reused {c : Circuit signature n 1} {z g : Fin c.size}
    (h : g.castSucc ∈ reusedGates (andWith c z)) (hne : z ≠ g) : g ∈ reusedGates c := by
  have hr := is_reused.mp h
  rw [readCount_andWith_castSucc, ite_eq_right hne, Nat.add_zero] at hr
  exact is_reused.mpr hr

private theorem visible_andWith {c : Circuit signature n 1} (h : Visible c)
    {z : Fin c.size} (hz : (c.program.lines z).op = Boolean.Op.const true) :
    Visible (andWith c z) := by
  have keep (g : Fin c.size) (hg : g ∈ reusedGates c) :
      g.castSucc ∈ reusedGates (andWith c z) := by
    apply is_reused.mpr
    rw [readCount_andWith_castSucc]
    exact (is_reused.mp hg).trans (Nat.le_add_right _ _)
  have op (g : Fin c.size) (hg : g.castSucc ∈ reusedGates (andWith c z)) :
      (c.program.lines g).op = Boolean.Op.const true := by
    by_cases e : z = g
    · exact e ▸ hz
    exact (h g (other_reused hg e)).1
  intro g
  change Fin (c.size + 1) at g
  induction g using Fin.lastCases with
  | last => exact fun hg => (last_not_reused c z hg).elim
  | cast g =>
    intro hg
    constructor
    · change ((c.program.gate (andLine c z)).lines g.castSucc).op = _
      rw [Program.lines_gate_castSucc]
      exact op g hg
    by_cases he : z = g
    · subst g
      apply and_source c z z 1
      change z.castSucc ∈ cutSources (andWith c z) (.gate z.castSucc)
      erw [cutSources_gate, ite_eq_left hg]
      exact Finset.mem_singleton_self _
    apply and_source c z g 0
    exact keep_source c (andLine c z) (andWith c z).outputs keep (fun i _ => op i)
      _ g (h g (other_reused hg he)).2

private theorem computes_and_true {c : Circuit signature n 1} {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) {z : Fin c.size}
    (hz : ∀ x, c.program.trace interpretation x (.gate z) = true) :
    (andWith c z).Computes interpretation (single f) := by
  intro x
  funext o
  rw [andWith, Circuit.eval_comp, Circuit.eval_oneGate]
  change (c.eval interpretation x 0 && c.program.trace interpretation x (.gate z)) = f x
  rw [hc x, hz x, Bool.and_true]
  rfl

-- The new constant joins the cut on its second read.
private theorem read_chain {c : Circuit signature n 1} {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) (hv : Visible c) {N : ℕ}
    (hr : ∀ g ∈ reusedGates c, N ≤ readCount c (.gate g)) (k : ℕ) :
    ∃ (d : Circuit signature n 1) (z : Fin d.size),
      d.Computes interpretation (single f) ∧ Visible d ∧
      (reusedGates d).card = (reusedGates c).card + (if 2 ≤ k then 1 else 0) ∧
      (d.program.lines z).op = Boolean.Op.const true ∧
      (∀ x, d.program.trace interpretation x (.gate z) = true) ∧
      readCount d (.gate z) = k ∧
      ∀ g ∈ reusedGates d, z ≠ g → N ≤ readCount d (.gate g) := by
  induction k with
  | zero =>
    refine ⟨addTrue c, Fin.last c.size, ?_, visible_addTrue hv, count_addTrue c, ?_, ?_,
      read_true c, ?_⟩
    · intro x
      funext o
      exact (Program.trace_gate_castSucc c.program (truth c) interpretation x
        (c.outputs o)).trans (congrFun (hc x) o)
    · change ((c.program.gate (truth c)).lines (Fin.last c.size)).op = _
      rw [Program.lines_gate_last]
      rfl
    · intro x
      change (c.program.gate (truth c)).eval interpretation x (Fin.last c.size) = _
      rw [Program.eval_gate_last]
      rfl
    · intro g
      change Fin (c.size + 1) at g
      induction g using Fin.lastCases with
      | last => exact fun _ h => (h rfl).elim
      | cast g =>
        rw [is_reused, read_old]
        exact fun hg _ => hr g (is_reused.mpr hg)
  | succ k ih =>
    obtain ⟨d, z, hd, h, hcard, hop, hz, hread, hother⟩ := ih
    refine ⟨andWith d z, z.castSucc, computes_and_true hd hz, visible_andWith h hop, ?_,
      ?_, ?_, ?_, ?_⟩
    · rw [card_reusedGates_andWith, hcard, hread]
      split_ifs <;> omega
    · change ((d.program.gate (andLine d z)).lines z.castSucc).op = _
      rw [Program.lines_gate_castSucc]
      exact hop
    · intro x
      exact (Program.trace_gate_castSucc d.program (andLine d z) interpretation x
        (.gate z)).trans (hz x)
    · rw [readCount_andWith_castSucc, hread, ite_eq_left rfl]
    · intro g
      change Fin (d.size + 1) at g
      induction g using Fin.lastCases with
      | last => exact fun hg => (last_not_reused d z hg).elim
      | cast g =>
        intro hg hne
        have e : z ≠ g := fun he => hne (congrArg Fin.castSucc he)
        rw [readCount_andWith_castSucc, ite_eq_right e, Nat.add_zero]
        exact hother g (other_reused hg e) e

/-- We can share exactly `k` gates, each a constant read at least `N` times and reached from
the output without passing another shared gate. -/
public theorem exists_true_chain (f : BooleanFunction n) (N k : ℕ) (hN : 2 ≤ N) :
    ∃ c : Circuit signature n 1, c.Computes interpretation (single f) ∧
      (reusedGates c).card = k ∧
      (∀ g ∈ reusedGates c, (c.program.lines g).op = Boolean.Op.const true ∧
        g ∈ cutSources c (c.outputs 0)) ∧
      ∀ g ∈ reusedGates c, N ≤ readCount c (.gate g) := by
  induction k with
  | zero =>
    obtain ⟨c, hc, hcard, _⟩ := exists_double_chain f 0
    exact ⟨c, hc, hcard, by simp [Finset.card_eq_zero.mp hcard]⟩
  | succ k ih =>
    obtain ⟨c, hc, hcard, hv, hr⟩ := ih
    obtain ⟨d, z, hd, h, he, _, _, hz, ho⟩ := read_chain hc hv hr N
    rw [hcard, ite_eq_left hN] at he
    refine ⟨d, hd, he, h, fun g hg => ?_⟩
    by_cases e : z = g
    · exact e ▸ hz.ge
    exact ho g hg e

end PNP.ReuseDepth
