/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.LimitedReuse
public import PNP.LimitedReuse.GuessCheck

/-! # Counting gate arguments, readers and leaves in cut formulas -/

namespace PNP.ReuseMass

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PNP.LimitedReuse
open PNP.LimitedReuse.GuessCheck

variable {n : ℕ} (c : Circuit signature n 1)

/-- The argument slots of gate `g`. -/
public abbrev Args (g : Fin c.size) := Fin (signature.Arity (c.program.lines g).op)

/-- Counting readers by their source gives the read count of the gate. -/
public theorem reader_count (g : Fin c.size) :
    (∑ r : Reader c, if source c r = .gate g then 1 else 0) = readCount c (.gate g) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [readCount, Finset.card_filter]
  rfl

/-- A gate has at most four Boolean assignments to its argument slots. -/
public theorem card_choices (g : Fin c.size) : Fintype.card (Args c g → Bool) ≤ 4 := by
  simp only [Fintype.card_fun, Fintype.card_bool, Args, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (Program.fanInAtMost_iff.mp c.program.fanInAtMost_two g)

/-- Changing the guesses at the cut never changes the number of input leaves. -/
public theorem cut_leaves (R : Finset (Fin c.size)) (τ ν : R → Bool) (w : Wire n c.size) :
    (cut c R τ w).leafSize = (cut c R ν w).leafSize := by
  induction w using c.program.wire_induction with
  | input i => simp only [cut.eq_1]
  | gate g ih =>
    by_cases h : g ∈ R
    · simp [cut_gate, h]
    · simp only [cut_gate, h, ↓reduceDIte, expand, Formula.leafSize_gate]
      exact Finset.sum_congr rfl fun a _ => ih a

end PNP.ReuseMass
