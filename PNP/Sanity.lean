/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Mutants

/-!
# A non-trivial language in P, and a strict mutation kill

`Mutants.lean` shows that one broken definition (`InP_mergedInput`, where every input is encoded
as the same word) collapses to just the empty and the full language. The real `PClass` contains
both of those too, so that alone does not tell the real definition apart from the broken one.

Here: the language "starts with a 1" is in the real `PClass` (a small machine reads the first bit,
writes the answer, then empties its input), but not in the broken class. So the real `InP` and
`InP_mergedInput` are different definitions, proved in Lean.

NOT proved here: that some language is outside `PClass` (that needs a diagonal argument), or
anything about P vs NP.
-/

@[expose] public section

namespace PNP.Sanity

open Computability Turing PNP.Mutants

/-- The language of bit strings that start with a 1. -/
def headTrue : Language Bool := {x | x.head? = some true}

/-- Its decider. -/
def headTrueFun (x : List Bool) : Bool := x.head? == some true

/-! ## The machine

Two stacks indexed by `Bool` (`false` = input, `true` = output), both over `Bool`. Two labels:
`false` (start) pops the first input bit, pushes the answer and jumps to `true`; `true` (drain)
pops until the input is empty, then halts. The state is one bit, and it is back at `false` when
the machine halts, as `haltList` needs. -/

/-- Drain: pop the input; if a letter came off, loop; otherwise halt. -/
def drainStmt : TM2.Stmt (CΓ Bool) Bool Bool :=
  .pop false (fun _ o => o.isSome) (.branch id (.goto fun _ => true) .halt)

/-- Start: pop the first bit, push whether it was a 1, go to the drain loop. -/
def startStmt : TM2.Stmt (CΓ Bool) Bool Bool :=
  .pop false (fun _ o => o == some true) (.push true id (.goto fun _ => true))

/-- The program: label `false` is the start, label `true` the drain loop. -/
def headProg : Bool → TM2.Stmt (CΓ Bool) Bool Bool
  | false => startStmt
  | true => drainStmt

def headTM : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := CΓ Bool
  Λ := Bool
  main := false
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := headProg

/-- The drain loop empties an input of length `n` in `n + 1` steps and halts. -/
theorem drainRun (s : List Bool) (o : List Bool) (v : Bool) :
    (flip bind (TM2.step headProg))^[s.length + 1] (some ⟨some true, v, stks s o⟩) =
      some ⟨none, false, stks [] o⟩ := by
  induction s generalizing v with
  | nil =>
    change some (TM2.stepAux TM2.Stmt.halt false
      (Function.update (stks ([] : List Bool) o) false [])) = _
    rw [update_stks_false]
    rfl
  | cons a s ih =>
    rw [List.length_cons, Function.iterate_succ_apply, fb_some, ← ih true]
    congr 1
    exact congrArg (fun S => some (TM2.Cfg.mk (some true) true S)) (update_stks_false (a :: s) s o)

/-- The first step: read the first bit, push the answer, jump to the drain loop. -/
theorem startStep (x : List Bool) :
    flip bind (TM2.step headProg) (some ⟨some false, false, stks x []⟩) =
      some ⟨some true, headTrueFun x, stks x.tail [headTrueFun x]⟩ := by
  change some (TM2.stepAux (.push true id (.goto fun _ => true)) (x.head? == some true)
    (Function.update (stks x []) false x.tail)) = _
  rw [update_stks_false]
  change some (TM2.stepAux (.goto fun _ => true) (x.head? == some true)
    (Function.update (stks x.tail []) true [x.head? == some true])) = _
  rw [update_stks_true]
  rfl

theorem initList_headTM (s : List Bool) :
    initList headTM s = (⟨some false, false, stks s []⟩ : TM2.Cfg (CΓ Bool) Bool Bool) :=
  congrArg (TM2.Cfg.mk _ _) (funext fun k => by cases k <;> rfl)

theorem haltList_headTM (o : List Bool) :
    haltList headTM o = (⟨none, false, stks [] o⟩ : TM2.Cfg (CΓ Bool) Bool Bool) :=
  congrArg (TM2.Cfg.mk _ _) (funext fun k => by cases k <;> rfl)

/-- The whole run: one start step, then the drain loop on the rest of the input. The input and
output are taken as any `s = x` and `o = [headTrueFun x]`, so callers need not rewrite inside the
machine's dependent types. -/
theorem headRun (x : List Bool) {s o : List Bool} (hs : s = x) (ho : o = [headTrueFun x]) :
    (flip bind headTM.step)^[x.tail.length + 1 + 1] (some (initList headTM s)) =
      some (haltList headTM o) := by
  rw [initList_headTM, haltList_headTM, hs, ho, Function.iterate_succ_apply]
  exact (congrArg (flip bind (TM2.step headProg))^[x.tail.length + 1] (startStep x)).trans
    (drainRun x.tail [headTrueFun x] (headTrueFun x))

/-- The machine decides `headTrue` in time `n + 2`. -/
noncomputable def headComputer :
    TM2ComputableInPolyTime listBoolEnc.encode encodingBoolBool.encode headTrueFun where
  tm := headTM
  inputAlphabet := .refl Bool
  outputAlphabet := .refl Bool
  time := .X + 2
  outputsFun x := ⟨⟨x.tail.length + 1 + 1, headRun x (List.map_id x) rfl⟩, by
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, listBoolEnc,
      List.length_tail, id_eq]
    omega⟩

theorem headTrueFun_iff (x : List Bool) : x ∈ headTrue ↔ headTrueFun x = true := by
  change x.head? = some true ↔ _
  simp [headTrueFun]

/-- **"Starts with a 1" is in P.** -/
theorem headTrue_mem_PClass : headTrue ∈ PClass :=
  ⟨headTrueFun, ⟨headComputer⟩, headTrueFun_iff⟩

/-- `headTrue` is neither empty nor everything. -/
theorem headTrue_nontrivial : [true] ∈ headTrue ∧ [false] ∉ headTrue :=
  ⟨rfl, fun h => Bool.false_ne_true (Option.some.inj h)⟩

/-- **Strict mutation kill.** The merged-input mutant does not contain `headTrue`. -/
theorem not_InP_mergedInput_headTrue : ¬ InP_mergedInput headTrue := by
  rw [InP_mergedInput_iff]
  rintro (h | h)
  · exact h _ headTrue_nontrivial.1
  · exact headTrue_nontrivial.2 (h _)

/-- So the real class and the merged-input mutant's class differ. -/
theorem PClass_ne_mergedInput : PClass ≠ {L | InP_mergedInput L} := fun h => by
  have hm : headTrue ∈ {L | InP_mergedInput L} := h ▸ headTrue_mem_PClass
  exact not_InP_mergedInput_headTrue hm

end PNP.Sanity
