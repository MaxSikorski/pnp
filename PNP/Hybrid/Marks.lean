/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse
import PNP.LimitedReuse.GuessCheck
import PNP.ReuseMass.Args

/-!
# Counting the pieces that depend on light gates

Mark a wire if a path from a light gate reaches it without crossing a heavy gate. Cut at
every reused gate and at every gate with two marked argument slots. Count as active all
light gates, all joins of two marked slots, and heavy gates with even one marked slot.
-/

namespace PNP.ReuseMass.Hybrid

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse
open PNP.LimitedReuse.GuessCheck

variable {n : ℕ} (c : Circuit signature n 1) (H : Finset (Fin c.size))

private inductive Reached : Wire n c.size → Prop
  | seed (g) : g ∈ reusedGates c \ H → Reached (.gate g)
  | along (g a) : g ∉ H → Reached ((c.program.lines g).wires a) → Reached (.gate g)

open scoped Classical in
private noncomputable def marked (g : Fin c.size) :=
  Finset.univ.filter fun a => Reached c H ((c.program.lines g).wires a)

private noncomputable def active : Finset (Fin c.size) :=
  Finset.univ.filter fun g =>
    g ∈ reusedGates c \ H ∨ (if g ∈ H then 1 else 2) ≤ (marked c H g).card

private theorem first_light_unmarked (hne : (reusedGates c \ H).Nonempty) :
    ∃ z ∈ reusedGates c \ H, ∀ a, ¬ Reached c H ((c.program.lines z).wires a) := by
  let z := (reusedGates c \ H).min' hne
  have earlier (g : Fin c.size) (a) :
      rank ((c.program.lines g).wires a) < rank (.gate g : Wire n c.size) := by
    cases e : (c.program.lines g).wires a with
    | input i => exact Nat.zero_lt_succ _
    | gate j => exact Nat.succ_lt_succ (c.program.lt_of_lines_wires_eq_gate g a j e)
  have lower (w : Wire n c.size) (h : Reached c H w) : z.val + 1 ≤ rank w := by
    induction h with
    | seed g hg => exact Nat.succ_le_succ (Finset.min'_le _ g hg)
    | along g a _ _ ih => exact ih.trans (earlier g a).le
  exact ⟨z, Finset.min'_mem _ _, fun a ha => Nat.not_le_of_lt (earlier z a) (lower _ ha)⟩

-- Count marked slots by source. Each marked gate outside the reused set can supply
-- at most one slot. Cancel that allowance against one marked slot entering the gate.
-- A heavy gate supplies no marked slots, so one incoming mark pays its entire cost.
private theorem card_active :
    (active c H).card ≤ ∑ g ∈ reusedGates c \ H, (1 + readCount c (.gate g)) := by
  classical
  let used (g : Fin c.size) := if g ∉ reusedGates c ∧ Reached c H (.gate g) then 1 else 0
  let bit (w : Wire n c.size) : ℕ := if Reached c H w then 1 else 0
  have atWire (w : Wire n c.size) :
      bit w = ∑ g, (if w = .gate g then 1 else 0) * bit (.gate g) := by
    cases w with
    | input i =>
      have h : ¬ Reached c H (.input i) := by intro h; cases h
      simp [bit, h]
    | gate j => simp [ite_mul]
  have total : (∑ r : Reader c, bit (source c r)) =
      ∑ g, readCount c (.gate g) * bit (.gate g) := by
    calc
      _ = ∑ r : Reader c, ∑ g, (if source c r = .gate g then 1 else 0) * bit (.gate g) :=
        Finset.sum_congr rfl fun r _ => atWire _
      _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, reader_count]
  have slots : (∑ g, (marked c H g).card) ≤ ∑ r : Reader c, bit (source c r) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma]
    simp only [marked, Finset.card_filter]
    exact Nat.le_add_right _ _
  have stop (g : Fin c.size) (hg : g ∈ H) : ¬ Reached c H (.gate g) := by
    intro h
    cases h with
    | seed _ h => exact (Finset.mem_sdiff.mp h).2 hg
    | along _ _ h _ => exact h hg
  have demand (g : Fin c.size) :
      (if g ∈ active c H then 1 else 0) + used g ≤
        (if g ∈ reusedGates c \ H then 1 else 0) + (marked c H g).card := by
    by_cases hh : g ∈ H
    · simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        hh, not_true_eq_false, and_false, false_or, ite_true, used, stop g hh, ite_false]
      split <;> omega
    by_cases hr : g ∈ reusedGates c
    · simp [active, used, hr, hh]
    by_cases h : Reached c H (.gate g)
    · have hp : 0 < (marked c H g).card := by
        cases h with
        | seed _ hl => exact (hr (Finset.mem_sdiff.mp hl).1).elim
        | along _ a _ ha =>
          exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      simp only [active, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, hr, hh,
        not_false_eq_true, and_true, ↓reduceIte, false_or, true_and, h, and_self, zero_add,
        Order.add_one_le_iff, gt_iff_lt, used]
      split <;> omega
    · simp only [active, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, hr, hh,
        not_false_eq_true, and_true, ↓reduceIte, false_or, true_and, h, and_false, add_zero,
        zero_add, used]
      split <;> omega
  have supply (g : Fin c.size) : readCount c (.gate g) * bit (.gate g) ≤
      (if g ∈ reusedGates c \ H then readCount c (.gate g) else 0) + used g := by
    by_cases hh : g ∈ H
    · simp [bit, stop g hh]
    by_cases h : g ∈ reusedGates c
    · simp [bit, used, h, hh, Reached.seed g (Finset.mem_sdiff.mpr ⟨h, hh⟩)]
    · have hone : readCount c (.gate g) < 2 := by simpa [reusedGates] using h
      by_cases hw : Reached c H (.gate g) <;> simp [used, bit, h, hw]
      omega
  have lo := Finset.sum_le_sum (s := Finset.univ) (fun g _ => demand g)
  have hi := (slots.trans_eq total).trans (Finset.sum_le_sum fun g _ => supply g)
  simp only [Finset.sum_add_distrib] at lo hi
  have count (s : Finset (Fin c.size)) : (∑ g, if g ∈ s then 1 else 0) = s.card := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [count, count] at lo
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hi
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- There is a cut `R` and a marking `P` of the wires such that: `R` includes every reused
gate; its active subset `A` fits in the light budget, and every cut gate outside `A` is heavy;
every cut gate that is not heavy is marked; the inputs of the cut gates outside `A`, and of one
chosen gate `z ∈ A`, are unmarked (the proof picks `z` to be the first light gate, but the
statement does not say so); and outside `R` at most one input of a gate is marked, and its mark
propagates to the gate. -/
public theorem exists_marks (hne : (reusedGates c \ H).Nonempty) :
    ∃ (R : Finset (Fin c.size)) (A : Finset R) (z : R) (P : Wire n c.size → Prop),
      reusedGates c ⊆ R ∧ z ∈ A ∧
      A.card ≤ (∑ g ∈ (reusedGates c \ H), (1 + readCount c (.gate g))) ∧
      (∀ g : R, g ∉ A → g.val ∈ H) ∧
      (∀ g : R, g ∉ A ∨ g = z → ∀ a, ¬ P ((c.program.lines g.val).wires a)) ∧
      (∀ g : R, g.val ∉ H → P (.gate g.val)) ∧
      (∀ g : Fin c.size, g ∉ R → ∀ a, P ((c.program.lines g).wires a) → P (.gate g)) ∧
      (∀ g : Fin c.size, g ∉ R → ∀ a b, P ((c.program.lines g).wires a) →
        P ((c.program.lines g).wires b) → a = b) := by
  classical
  let R := active c H ∪ H
  let A := Finset.univ.filter fun g : R => g.val ∈ active c H
  have mem (g : R) : g ∈ A ↔ g.val ∈ active c H := by simp [A]
  have inactive (g : R) (hg : g ∉ A) : g.val ∈ H :=
    (Finset.mem_union.mp g.property).resolve_left (mt (mem g).mpr hg)
  have outside {g} (hg : g ∉ R) : g ∉ H := fun h => hg (Finset.mem_union_right _ h)
  have light {g} (hg : g ∈ reusedGates c \ H) : g ∈ active c H :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hg⟩
  obtain ⟨z, hz, hfirst⟩ := first_light_unmarked c H hne
  refine ⟨R, A, ⟨z, Finset.mem_union_left _ (light hz)⟩, Reached c H, ?_,
    (mem _).mpr (light hz), ?_, inactive, ?_, ?_, ?_, ?_⟩
  · intro g hg
    by_cases hh : g ∈ H
    · exact Finset.mem_union_right _ hh
    · exact Finset.mem_union_left _ (light (Finset.mem_sdiff.mpr ⟨hg, hh⟩))
  · exact (Finset.card_le_card_of_injOn Subtype.val
      (fun g hg => (mem g).mp hg) Subtype.val_injective.injOn).trans (card_active c H)
  · rintro g (hg | rfl)
    · intro a ha
      apply hg
      apply (mem g).mpr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, Or.inr ?_⟩
      rw [ite_eq_left (inactive g hg)]
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
    · exact hfirst
  · intro g hg
    have ha := (Finset.mem_union.mp g.property).resolve_right hg
    rcases (Finset.mem_filter.mp ha).2 with hl | hm
    · exact .seed _ hl
    · rw [ite_eq_right hg] at hm
      obtain ⟨a, h⟩ := Finset.card_pos.mp (by omega : 0 < (marked c H g.val).card)
      exact .along g.val a hg (Finset.mem_filter.mp h).2
  · intro g hg a ha
    exact .along g a (outside hg) ha
  · intro g hg a b ha hb
    have hone : (marked c H g).card ≤ 1 := by
      by_contra! h
      apply hg
      apply Finset.mem_union_left
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
      rw [ite_eq_right (outside hg)]
      exact h
    exact Finset.card_le_one.mp hone a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

end PNP.ReuseMass.Hybrid
