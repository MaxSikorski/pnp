/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ToSingleTape.Correct
public import CslibFrontier.Computability.Machines.Turing.SingleTape.Decision

/-!
# A multi-tape decider gives a one-tape decider (bridge step S2)

cslib-frontier's `toSingleTape` simulates a multi-tape machine on one tape, with a quadratic
slowdown. This file restates its correctness theorem as a decision procedure.

Words over an input alphabet `α` reach the machine through a letter map `ι : α → Symbol`. If the
multi-tape machine `tm`, on every input `x.map ι`, outputs within time `t |x|` and space `s |x|`
a list whose first letter is `yes` exactly when `x ∈ L`, then the one-tape machine
`tm.toSingleTape` decides `L` answering under the head (`DecidesByHeadInTime`), within
`4 (2k + 10)² (t n + 1) (n + t n + 1)` steps on inputs of length `n`. Only words of the form
`x.map ι` are constrained, so a decider that misbehaves on other words is fine.

"Answering under the head" is a weak output form: the rest of the final tape is unconstrained.
The one-tape machine's alphabet is `Symbol ⊕ Cell k Symbol` (much larger than `Symbol`), and the
space bound `s` is only needed to apply the simulation theorem.

This is bridge step S2. Later steps turn the one-tape machine into one of Cook's machines (S6).
Nothing here mentions Cook's model yet, and nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM Cslib.Turing

/-- **Bridge step S2.** A multi-tape machine that decides `L` within time `t |x|` and space
`s |x|` on inputs `x.map ι` (its output starts with `yes` exactly on `L`) gives, through
`toSingleTape`, a one-tape machine that decides `L` answering under the head, in time
`4 (2k + 10)² (t n + 1) (n + t n + 1)`. -/
theorem decidesByHeadInTime_toSingleTape {k : ℕ} {Symbol State α : Type} [Fintype Symbol]
    [Fintype State] (tm : MultiTapeTM k Symbol State) (ι : α → Symbol) {L : Language α}
    {yes : Symbol} {t s : ℕ → ℕ}
    (h : ∀ x : List α, ∃ y : List Symbol,
      tm.ComputesInTimeAndSpace (x.map ι) y (t x.length) (s x.length) ∧
        (y.head? = some yes ↔ x ∈ L)) :
    tm.toSingleTape.DecidesByHeadInTime (Sum.inl ∘ ι) L (Sum.inl yes)
      (fun n => 4 * (2 * k + 10) ^ 2 * (t n + 1) * (n + t n + 1)) := by
  intro x
  obtain ⟨y, hy, hL⟩ := h x
  have hrun := tm.outputsWithinTime_toSingleTape_of_computesInTimeAndSpace hy
  rw [List.map_map, List.length_map] at hrun
  refine ⟨tm.toSingleTape.haltCfg (y.map Sum.inl), hrun, rfl, ?_⟩
  rw [← hL]
  cases y <;> simp [SingleTapeTM.haltCfg, BiTape.mk₁, BiTape.nil]

end PNP.Cook
