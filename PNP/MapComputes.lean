/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Map

/-!
# Renaming a machine's states and symbols keeps what it computes (bridge step S3)

cslib-frontier's `Turing.MultiTapeTM.map eS eY tm` is the multi-tape machine `tm` with its states
renamed by the injection `eS` and its tape symbols renamed by the injection `eY`
(`MultiTape/Map.lean`). On renamed configurations it does what `tm` does, step for step.

This file proves that renaming keeps a computation with its bounds
(`computesInTimeAndSpace_map`): if `tm` computes `output` from `input` within `t` steps and `s`
work-tape cells, the renamed machine computes the renamed output from the renamed input within the
same `t` and `s`. The proof renames the run of `tm` one configuration at a time. Renaming moves no
head, so the renamed run has the same number of steps and visits the same tape cells.

This is bridge step S3. Step S5 (`CslibToSingleTape.lean`) uses it to move the binary machine
that cslib-frontier's P provides onto the alphabet `S ⊕ Bool`, where it can run after the
letter-code machine of step S4.

The theorem is fully proved (2026-12-08). Not proved here: the way back (from a computation of
the renamed machine to one of `tm`), and anything about inputs that are not renamed inputs; step
S5 needs neither. The letter code (S4) and the rest of the bridge are in other files.
Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Turing.MultiTapeTM

/-- **Bridge step S3.** Renaming a machine's states by the injection `eS` and its symbols by the
injection `eY` keeps what it computes: if `tm` computes `output` from `input` within `t` steps and
`s` work-tape cells, the renamed machine computes `output.map eY` from `input.map eY` within the
same `t` steps and `s` cells. -/
theorem computesInTimeAndSpace_map {k : ℕ} {Symbol State Symbol' State' : Type*}
    (eS : State ↪ State') (eY : Symbol ↪ Symbol') {tm : MultiTapeTM k Symbol State}
    {input output : List Symbol} {t s : ℕ} (h : tm.ComputesInTimeAndSpace input output t s) :
    (tm.map eS eY).ComputesInTimeAndSpace (input.map eY) (output.map eY) t s := by
  -- a run of `tm` from the start that halts with `output` within the bounds
  obtain ⟨p, hhead, hhalt, hout, ht, hs⟩ := computesInTimeAndSpace_iff_exists_runPath.mp h
  -- renaming sends every step of `tm` to a step of the renamed machine (`step_map`)
  let f : (tm.stepRel input).Hom ((tm.map eS eY).stepRel (input.map eY)) :=
    ⟨Cfg.map eS eY, fun {c c'} hc => by
      change (tm.map eS eY).Step (c.map eS eY) (c'.map eS eY)
      have hc' : tm.step c = c' := step_iff.mp hc
      rw [step_iff, step_map, hc']⟩
  -- the renamed run (`RelSeries.map`; `MultiTapeNTM.RunPath.map` keeps the alphabet) has the
  -- same number of steps
  refine computesInTimeAndSpace_iff_exists_runPath.mpr ⟨RelSeries.map p f, ?_, ?_, ?_, ht, ?_⟩
  · change p.head.map eS eY = _
    rw [hhead]
    exact Cfg.map_init eS eY tm.q₀
  · change (p.last.map eS eY).state = none
    simp [hhalt]
  · change (p.last.map eS eY).output = _
    simp [hout]
  · -- renaming moves no head, so the renamed run visits the same cells as `p`
    exact hs

end PNP.Cook
