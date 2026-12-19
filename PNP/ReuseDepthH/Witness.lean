/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseDepth
public import PNP.ReuseLadder
import PNP.ReuseDepth.TrueChain
import PNP.MoreReuse.LineReads

/-!
# A second layer above shared constants

We append an AND that reads the old output twice. It makes that output a reused gate,
but it cannot change the cuts below it. The old output's inputs still see all the shared
constants, so its defining formula has a wide cut.
-/

namespace PNP.ReuseDepthH

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open PNP.LimitedReuse PNP.LimitedReuse.GuessCheck PNP.CutWidth PNP.ReuseDepth
open scoped BigOperators
open PNP.MoreReuse PNP.ReuseMass

variable {n : ℕ}

private theorem input_rank (c : Circuit signature n 1) (g : Fin c.size)
    (a : Fin (signature.Arity (c.program.lines g).op)) :
    rank ((c.program.lines g).wires a) ≤ g.val := by
  cases h : (c.program.lines g).wires a with
  | input i => exact Nat.zero_le _
  | gate j => exact c.program.lt_of_lines_wires_eq_gate g a j h

private theorem source_rank (c : Circuit signature n 1) (w : Wire n c.size) :
    ∀ j ∈ cutSources c w, j.val < rank w := by
  induction w using c.program.wire_induction with
  | input i => simp [cutSources_input]
  | gate g ih =>
    rw [cutSources_gate]
    intro j hj
    split at hj
    · obtain rfl := Finset.mem_singleton.mp hj
      exact Nat.lt_succ_self _
    · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
      exact ((ih a j ha).trans_le (input_rank c g a)).trans (Nat.lt_succ_self _)

private theorem reused_away (c : Circuit signature n 1) (y g : Fin c.size) (hne : y ≠ g) :
    g.castSucc ∈ reusedGates (andWith c y) ↔ g ∈ reusedGates c := by
  have mem (d : Circuit signature n 1) (i : Fin d.size) :
      i ∈ reusedGates d ↔ 2 ≤ readCount d (.gate i) := by simp [reusedGates]
  erw [mem, mem, readCount_andWith_castSucc, ite_eq_right hne, Nat.add_zero]

-- A walk starting below y only visits gates whose read counts have not changed.
private theorem source_below (c : Circuit signature n 1) (y : Fin c.size)
    (w : Wire n c.size) (hw : rank w ≤ y.val) (j : Fin c.size) (hj : j ∈ cutSources c w) :
    j.castSucc ∈ cutSources (andWith c y) w.castSucc := by
  induction w using c.program.wire_induction with
  | input i => simp [cutSources_input] at hj
  | gate g ih =>
    change g.val + 1 ≤ y.val at hw
    have he := reused_away c y g (by omega)
    rw [cutSources_gate] at hj
    change j.castSucc ∈ cutSources (andWith c y) (.gate g.castSucc)
    erw [cutSources_gate]
    by_cases hg : g ∈ reusedGates c
    · rw [ite_eq_left hg] at hj
      obtain rfl := Finset.mem_singleton.mp hj
      erw [ite_eq_left (he.mpr hg)]
      exact Finset.mem_singleton_self _
    rw [ite_eq_right hg] at hj
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
    erw [ite_eq_right (mt he.mp hg)]
    change j.castSucc ∈ Finset.univ.biUnion fun b =>
      cutSources (andWith c y) (((c.program.gate (andLine c y)).lines g.castSucc).wires b)
    erw [Program.lines_gate_castSucc]
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      ih a ((input_rank c g a).trans (by omega)) ha⟩

private theorem output_gate (c : Circuit signature n 1)
    (many : 2 ≤ (cutSources c (c.outputs 0)).card) :
    ∃ y, c.outputs 0 = .gate y ∧ y ∉ reusedGates c ∧ readCount c (.gate y) = 1 := by
  cases hout : c.outputs 0 with
  | input i => simp [hout, cutSources_input] at many
  | gate y =>
    have hy : y ∉ reusedGates c := by
      intro h
      simp [hout, cutSources_gate, h] at many
    refine ⟨y, rfl, hy, ?_⟩
    have pos : 0 < (Finset.univ.filter fun o => c.outputs o = .gate y).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout⟩⟩
    have small : readCount c (.gate y) < 2 := by simpa [reusedGates] using hy
    unfold readCount at small ⊢
    omega

private theorem layers (c : Circuit signature n 1) (y : Fin c.size)
    (hc : ∀ g ∈ reusedGates c, (c.program.lines g).op = Boolean.Op.const true) :
    ∃ layer : Fin (andWith c y).size → ℕ, ∀ g ∈ reusedGates (andWith c y), layer g < 2 ∧
      ∀ i, ∀ j ∈ cutSources (andWith c y) (((andWith c y).program.lines g).wires i),
        layer j < layer g := by
  let d := andWith c y
  have other (g : Fin d.size) (hg : g ∈ reusedGates d) (hne : g ≠ y.castSucc) :
      (d.program.lines g).op = Boolean.Op.const true := by
    change Fin (c.size + 1) at g
    induction g using Fin.lastCases with
    | last =>
      have h := (Finset.mem_filter.mp hg).2
      erw [readCount_andWith_last] at h
      omega
    | cast g =>
      change ((c.program.gate (andLine c y)).lines g.castSucc).op = _
      rw [Program.lines_gate_castSucc]
      exact hc g ((reused_away c y g (fun e => hne (congrArg Fin.castSucc e.symm))).mp hg)
  refine ⟨fun g => if g.val = y.val then 1 else 0, fun g hg => ⟨?_, ?_⟩⟩
  · dsimp only
    split <;> omega
  intro i j hj
  by_cases he : g.val = y.val
  · have lt := (source_rank d _ j hj).trans_le (input_rank d g i)
    have ne : j.val ≠ y.val := by omega
    simp [he, ne]
  · have h := Nat.zero_lt_of_lt i.isLt
    change 0 < signature.Arity (d.program.lines g).op at h
    rw [other g hg (fun e => he (congrArg Fin.val e))] at h
    exact (Nat.not_lt_zero _ h).elim

private theorem outside {m : ℕ} (hm : 33 ≤ m) (d : Circuit signature (2 ^ m) 1)
    (U : Finset (Fin d.size)) (sub : U ⊆ reusedGates d) (card : U.card = m ^ 2 - 1)
    (reads : ∀ g ∈ U, 2 ^ m ≤ readCount d (.gate g))
    (width : ∀ k, CutWidthLE d k → m ^ 2 - 1 ≤ k) : ¬ PNP.ReuseLadder.InLadder m d := by
  have sq : 2 * m ≤ m ^ 2 := by rw [pow_two]; gcongr; omega
  intro h
  rcases h with mass | ⟨k, hk, _, pow⟩ | ⟨H, _, heavy, light⟩
  · obtain ⟨g, hg⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
    have fan : readCount d (.gate g) ≤ reusedFanOut d :=
      Finset.single_le_sum (f := fun j => readCount d (.gate j)) (fun _ _ => Nat.zero_le _) (sub hg)
    have hr := reads g hg
    have hp : (2 : ℕ) ^ (300 * (m / 396) - 7) < 2 ^ m :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  · have := width k hk
    have := Nat.lt_two_pow_self (n := k)
    omega
  · obtain ⟨g, hg⟩ := Finset.sdiff_nonempty_of_card_lt_card (show H.card < U.card by omega)
    obtain ⟨hU, hH⟩ := Finset.mem_sdiff.mp hg
    have cost : 1 + readCount d (.gate g) ≤ lightMass d H :=
      Finset.single_le_sum (f := fun j => 1 + readCount d (.gate j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_sdiff.mpr ⟨sub hU, hH⟩)
    have hr := reads g hU
    have hp : (2 : ℕ) ^ (86 * (m / 564)) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- Sharing the old output adds a second layer and keeps all the old constants in its cut. -/
public theorem exists_layered_beyond_caps (m : ℕ) (hm : 33 ≤ m) (f : BooleanFunction (2 ^ m)) :
    ∃ c : Circuit signature (2 ^ m) 1,
      c.Computes interpretation (single f) ∧
        (∃ layer : Fin c.size → ℕ, ∀ g ∈ reusedGates c, layer g < 2 ∧
          ∀ i, ∀ j ∈ cutSources c ((c.program.lines g).wires i), layer j < layer g) ∧
        ¬ DepthOne c ∧ (reusedGates c).card = m ^ 2 ∧ m < 3 * (reusedGates c).card ∧
        ¬ PNP.ReuseLadder.InLadder m c ∧ ∀ k, CutWidthLE c k → m ^ 2 - 1 ≤ k := by
  have hN : 2 ≤ 2 ^ m := Nat.le_self_pow (by omega) _
  obtain ⟨c, hc, count, visible, hr⟩ := exists_true_chain f (2 ^ m) (m ^ 2 - 1) hN
  have sq : 2 * m ≤ m ^ 2 := by rw [pow_two]; gcongr; omega
  have sub : reusedGates c ⊆ cutSources c (c.outputs 0) := fun g hg => (visible g hg).2
  obtain ⟨y, hout, hy, read⟩ := output_gate c
    ((show 2 ≤ (reusedGates c).card by omega).trans (Finset.card_le_card sub))
  let d := andWith c y
  have top : y.castSucc ∈ reusedGates d := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    erw [readCount_andWith_castSucc, read, ite_eq_left rfl]
  have total : (reusedGates d).card = m ^ 2 := by
    unfold d
    rw [card_reusedGates_andWith, read, ite_eq_left rfl, count]
    omega
  let U : Finset (Fin d.size) := (reusedGates c).image Fin.castSucc
  have card : U.card = m ^ 2 - 1 := by
    rw [← count]
    exact Finset.card_image_of_injective _ (Fin.castSucc_injective _)
  have reads : ∀ g ∈ U, 2 ^ m ≤ readCount d (.gate g) := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    erw [readCount_andWith_castSucc]
    exact (hr j hj).trans (Nat.le_add_right _ _)
  have kept : U ⊆ reusedGates d := fun g hg =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN.trans (reads g hg)⟩
  have wide : m ^ 2 - 1 ≤ (Finset.univ.biUnion fun a =>
      cutSources d ((d.program.lines y.castSucc).wires a)).card := by
    rw [← card]
    refine Finset.card_le_card fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    have h := sub hj
    rw [hout, cutSources_gate, ite_eq_right hy] at h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    change j.castSucc ∈ Finset.univ.biUnion fun b =>
      cutSources d (((c.program.gate (andLine c y)).lines y.castSucc).wires b)
    erw [Program.lines_gate_castSucc]
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
      source_below c y _ (input_rank c y a) j ha⟩
  have width : ∀ k, CutWidthLE d k → m ^ 2 - 1 ≤ k :=
    fun _ hk => wide.trans (hk.2 _ top)
  refine ⟨d, computes_andWith hc y ?_, layers c y (fun g hg => (visible g hg).1), ?_,
    total, by omega, outside hm d U kept card reads width, width⟩
  · intro x
    rw [← hout]
    exact congrFun (hc x) 0
  · intro hd
    obtain ⟨j, hj⟩ := Finset.card_pos.mp ((show 0 < m ^ 2 - 1 by omega).trans_le wide)
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
    rw [hd _ top i] at hi
    exact Finset.notMem_empty j hi

end PNP.ReuseDepthH
