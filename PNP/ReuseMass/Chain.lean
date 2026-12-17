/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse.LineReads

/-! # An AND chain with double reads before and after a run of reads of one gate -/

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse PNP.MoreReuse

variable {n : ℕ}

-- The first run of double reads ends at z. Read z another h times.
private theorem first_chain (f : BooleanFunction n) (a h : ℕ) :
    ∃ (c : Circuit signature n 1) (z : Fin c.size),
      c.Computes interpretation (single f) ∧
      (reusedGates c).card = a + (if h = 0 then 0 else 1) ∧
      (∀ x, c.program.trace interpretation x (.gate z) = f x) ∧
      readCount c (.gate z) = h + 1 ∧
      (∀ g, g ≠ z → readCount c (.gate g) ≤ 2) ∧
      ∃ o, c.outputs 0 = .gate o ∧ readCount c (.gate o) = 1 ∧ ∀ i, i ≤ o := by
  induction h with
  | zero =>
    obtain ⟨c, hc, hcard, ho, z, hout, hr, hmax⟩ := exists_double_chain f a
    refine ⟨c, z, hc, hcard, ?_, hr, fun g _ => ho g, z, hout, hr, hmax⟩
    intro x
    rw [← hout]
    exact congrFun (hc x) 0
  | succ h ih =>
    obtain ⟨c, z, hc, hcard, hz, hr, ho, _⟩ := ih
    refine ⟨andWith c z, z.castSucc, computes_andWith hc z hz, ?_, ?_, ?_, ?_,
      Fin.last c.size, rfl, readCount_andWith_last c z, Fin.le_last⟩
    · rw [card_reusedGates_andWith, hcard, hr]
      by_cases h0 : h = 0 <;> simp [h0]
    · intro x
      exact (Program.trace_gate_castSucc c.program (andLine c z) interpretation x
        (.gate z)).trans (hz x)
    · rw [readCount_andWith_castSucc, hr, ite_eq_left rfl]
    · refine Fin.lastCases (n := c.size)
        (fun _ => (readCount_andWith_last c z).le.trans (by decide)) ?_
      intro g hgz
      have hne : g ≠ z := fun he => hgz (congrArg Fin.castSucc he)
      rw [readCount_andWith_castSucc, ite_eq_right hne.symm, Nat.add_zero]
      exact ho g hne

/-- A chain of `a` double reads, then reads of one gate `z` up to `h + 1` reads, then `b` double
reads: `a + b + 1` reused gates, `z` read `h + 1` times and every other reused gate twice. `W`
holds at the end if it holds for every circuit with `a + 1` reused gates and survives each final
doubling of a fresh last output. -/
public theorem exists_chain (f : BooleanFunction n) (a h b : ℕ) (hh : 0 < h)
    (W : Circuit signature n 1 → Prop)
    (base : ∀ c, (reusedGates c).card = a + 1 → W c)
    (keep : ∀ {c}, W c → ∀ {o}, c.outputs 0 = .gate o → (∀ i, i ≤ o) → W (andWith c o)) :
    ∃ c : Circuit signature n 1, c.Computes interpretation (single f) ∧
      (reusedGates c).card = a + b + 1 ∧ W c ∧
      ∃ z ∈ reusedGates c, readCount c (.gate z) = h + 1 ∧
        ∀ g ∈ reusedGates c, g ≠ z → readCount c (.gate g) = 2 := by
  have chain (j : ℕ) : ∃ (c : Circuit signature n 1) (z : Fin c.size),
      c.Computes interpretation (single f) ∧ (reusedGates c).card = a + j + 1 ∧ W c ∧
      readCount c (.gate z) = h + 1 ∧ (∀ g, g ≠ z → readCount c (.gate g) ≤ 2) ∧
      ∃ o, c.outputs 0 = .gate o ∧ readCount c (.gate o) = 1 ∧ ∀ i, i ≤ o := by
    induction j with
    | zero =>
      obtain ⟨c, z, hc, hcard, _, hr, ho, hout⟩ := first_chain f a h
      rw [ite_eq_right hh.ne'] at hcard
      exact ⟨c, z, hc, hcard, base c hcard, hr, ho, hout⟩
    | succ j ih =>
      obtain ⟨c, z, hc, hcard, hw, hr, ho, o, hout, hread, hmax⟩ := ih
      have hne : o ≠ z := by intro e; subst o; omega
      have hv (x) : c.program.trace interpretation x (.gate o) = f x := by
        rw [← hout]
        exact congrFun (hc x) 0
      refine ⟨andWith c o, z.castSucc, computes_andWith hc o hv, ?_, keep hw hout hmax,
        ?_, ?_, Fin.last c.size, rfl, readCount_andWith_last c o, Fin.le_last⟩
      · rw [card_reusedGates_andWith, hcard, ite_eq_left hread, Nat.add_assoc a j]
      · rw [readCount_andWith_castSucc, ite_eq_right hne, Nat.add_zero, hr]
      · refine Fin.lastCases (n := c.size)
          (fun _ => (readCount_andWith_last c o).le.trans (by decide)) ?_
        intro g hgz
        rw [readCount_andWith_castSucc]
        by_cases he : o = g
        · subst g
          simp [hread]
        · simpa [he] using ho g (fun e => hgz (congrArg Fin.castSucc e))
  obtain ⟨c, z, hc, hcard, hw, hr, ho, _⟩ := chain b
  refine ⟨c, hc, hcard, hw, z, ?_, hr, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · exact fun g hg hgz => le_antisymm (ho g hgz) (Finset.mem_filter.mp hg).2

end PNP.ReuseMass
