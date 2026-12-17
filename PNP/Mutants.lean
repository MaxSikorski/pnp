/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Basic

/-!
# Mutation tests for the definitions

Each mutant below is one plausible mistake in `InP` or `InNP` (a dropped clause, a quantifier in
the wrong place, an encoding that loses information). Each one is proved to break: six collapse to
every language, and the merged-input mutant collapses to just the empty and the full language. If
our real definitions had one of these mistakes, P would be meaningless.

Along the way: a small machine that empties its input and writes a fixed answer, so every constant
function is polynomial-time computable; the real `PClass` contains the empty and the full language
(sanity facts); and determinism of Mathlib's machines (a run cannot halt in two ways).

NOT proved here: that the real classes do not collapse too. Elsewhere, `Sanity.lean` (a
non-trivial language inside `PClass`), `OutsideP.lean` (a language outside it) and `OutsideNP.lean`
(a language outside `NPClass`) separate all seven mutants from the real definitions. Nothing here
is a result about P vs NP.

We combined proofs from three independent attempts and checked them (2026-12-05).
-/

@[expose] public section

namespace PNP.Mutants
open Computability

/-! ## Helpers: a machine that empties its input stack and writes a fixed word

Two stacks, indexed by `Bool`: stack `false` holds the input (letters `α`), stack `true` the
output (bits). One label, internal state `Bool`, initial state `false`. The one statement pops
the input stack and records whether a letter came off; if so it jumps back to itself, otherwise
it pushes the fixed word `w` and halts, with the state back at `false` and the input stack empty,
as `haltList` needs. On an input of length `n` it has halted after `n + 1` steps. -/

section Helpers
open Turing

/-- Stack alphabets: the input stack `false` uses `α`, the output stack `true` uses `Bool`. -/
abbrev CΓ (α : Type) : Bool → Type
  | false => α
  | true => Bool

/-- The stacks with `s` on the input stack and `o` on the output stack. -/
def stks {α : Type} (s : List α) (o : List Bool) : ∀ k, List (CΓ α k)
  | false => s
  | true => o

theorem update_stks_false {α : Type} (s s' : List α) (o : List Bool) :
    Function.update (stks s o) false s' = stks s' o := by
  funext k; cases k <;> rfl

theorem update_stks_true {α : Type} (s : List α) (o o' : List Bool) :
    Function.update (stks s o) true o' = stks s o' := by
  funext k; cases k <;> rfl

/-- `pushList w q` pushes the bits of `w` so that the output stack then starts with `w`,
and continues with `q`. -/
def pushList {α : Type} : List Bool → TM2.Stmt (CΓ α) Unit Bool → TM2.Stmt (CΓ α) Unit Bool
  | [], q => q
  | b :: w, q => pushList w (.push true (fun _ => b) q)

theorem stepAux_pushList {α : Type} (w : List Bool) (q : TM2.Stmt (CΓ α) Unit Bool) (v : Bool)
    (s : List α) (o : List Bool) :
    TM2.stepAux (pushList w q) v (stks s o) = TM2.stepAux q v (stks s (w ++ o)) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    rw [pushList, ih]
    exact congrArg (TM2.stepAux q v) (update_stks_true s (w ++ o) (b :: (w ++ o)))

/-- The program: pop the input; if a letter came off, loop; otherwise write `w` and halt. -/
def constStmt {α : Type} (w : List Bool) : TM2.Stmt (CΓ α) Unit Bool :=
  .pop false (fun _ o => o.isSome) (.branch id (.goto fun _ => ()) (pushList w .halt))

/-- The machine that empties its input stack and then outputs `w`. -/
def constTM (α : Type) [Fintype α] (w : List Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := CΓ α
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  Γk₀Fin := inferInstanceAs (Fintype α)
  m _ := constStmt w

/-- One step of `flip bind f` from a live configuration is one step of `f`. -/
theorem fb_some {σ : Type*} (f : σ → Option σ) (a : σ) : flip bind f (some a) = f a := rfl

theorem iterate_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none :=
  Function.iterate_fixed rfl n

/-- The whole run on concrete configurations: `s.length + 1` steps, from any starting state. -/
theorem constRun {α : Type} (w : List Bool) (s : List α) (v : Bool) :
    (flip bind (TM2.step fun _ : Unit => constStmt (α := α) w))^[s.length + 1]
      (some ⟨some (), v, stks s []⟩) = some ⟨none, false, stks [] w⟩ := by
  induction s generalizing v with
  | nil =>
    change some (TM2.stepAux (pushList w .halt) false
      (Function.update (stks ([] : List α) []) false [])) = _
    rw [update_stks_false, stepAux_pushList, List.append_nil]
    rfl
  | cons a s ih =>
    rw [List.length_cons, Function.iterate_succ_apply, fb_some, ← ih true]
    congr 1
    exact congrArg (fun S => some (TM2.Cfg.mk (some ()) true S)) (update_stks_false (a :: s) s [])

theorem initList_constTM {α : Type} [Fintype α] (w : List Bool) (s : List α) :
    initList (constTM α w) s = (⟨some (), false, stks s []⟩ : TM2.Cfg (CΓ α) Unit Bool) :=
  congrArg (TM2.Cfg.mk _ _) (funext fun k => by cases k <;> rfl)

theorem haltList_constTM {α : Type} [Fintype α] (w : List Bool) :
    haltList (constTM α w) w = (⟨none, false, stks [] w⟩ : TM2.Cfg (CΓ α) Unit Bool) :=
  congrArg (TM2.Cfg.mk _ _) (funext fun k => by cases k <;> rfl)

/-- On any input `s`, the machine outputs `w` after `s.length + 1` steps. The output is taken as
any `o` equal to `w`, so that callers need not rewrite inside the machine's dependent types. -/
theorem constTM_run {α : Type} [Fintype α] (w : List Bool) (s : List α) {o : List Bool}
    (ho : o = w) :
    (flip bind (constTM α w).step)^[s.length + 1] (some (initList (constTM α w) s)) =
      some (haltList (constTM α w) o) := by
  subst ho
  rw [initList_constTM, haltList_constTM]
  exact constRun o s false

/-- The machine `constTM`, packaged: it computes, in time `n + 1`, any `f` whose encoded answer
is always the same word `w`. -/
noncomputable def constComputer {X Y α : Type} [Fintype α] (ea : X → List α)
    (eb : Y → List Bool) (f : X → Y) (w : List Bool) (hw : ∀ x, eb (f x) = w) :
    TM2ComputableInPolyTime ea eb f where
  tm := constTM α w
  inputAlphabet := .refl α
  outputAlphabet := .refl Bool
  time := .X + 1
  outputsFun x := ⟨⟨_, constTM_run w _ ((List.map_id _).trans (hw x))⟩,
    -- `simp` alone cannot see through `List.map` at the machine's alphabet type
    le_of_eq ((congrArg (· + 1) (List.length_map ..)).trans (by simp))⟩

/-! ## Helpers: determinism -/

/-- Determinism: a run cannot stop at two different halted configurations. -/
theorem halted_unique {σ : Type*} {f : σ → Option σ} {a b c : σ} {n m : ℕ}
    (h₁ : (flip bind f)^[n] (some a) = some b) (h₂ : (flip bind f)^[m] (some a) = some c)
    (hb : f b = none) (hc : f c = none) : b = c := by
  wlog hnm : n ≤ m generalizing b c n m
  · exact (this h₂ h₁ hc hb (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hnm
  rw [Function.iterate_add_apply, h₁] at h₂
  cases d with
  | zero => exact Option.some.inj h₂
  | succ d =>
    rw [Function.iterate_succ_apply, fb_some, hb, iterate_none] at h₂
    cases h₂

/-- The halting configuration determines the output word. -/
theorem haltList_inj (tm : FinTM2) {o₁ o₂ : List (tm.Γ tm.k₁)}
    (h : haltList tm o₁ = haltList tm o₂) : o₁ = o₂ := by
  simpa [haltList] using congrArg (fun c => c.stk tm.k₁) h

/-- If every input is encoded as the same word, every computed function is constant. -/
theorem mergedInput_const {f : List Bool → Bool}
    (M : TM2ComputableInPolyTime (fun _ : List Bool => ([] : List Bool))
      encodingBoolBool.encode f) (x y : List Bool) : f x = f y :=
  encodingBoolBool.encode_injective <| List.map_injective_iff.2 M.outputAlphabet.symm.injective <|
    haltList_inj M.tm <|
      halted_unique (M.outputsFun x).evals_in_steps (M.outputsFun y).evals_in_steps rfl rfl

end Helpers

/-! ## Machines needed: a machine that empties its input stack and writes a fixed answer -/

/-- Every constant function is computable in polynomial time, for any encoding of the input
over a finite alphabet. -/
theorem const_polyTime {X α : Type} [Finite α] (ea : X → List α) (b : Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime ea encodingBoolBool.encode (fun _ : X => b)) :=
  have := Fintype.ofFinite α
  ⟨constComputer ea encodingBoolBool.encode (fun _ : X => b) [b] (fun _ => rfl)⟩

/-- With an output encoding that forgets the answer, every function looks computable. -/
theorem forgetful_polyTime {X α : Type} [Finite α] (ea : X → List α) (f : X → Bool) :
    Nonempty (Turing.TM2ComputableInPolyTime ea (fun _ : Bool => ([] : List Bool)) f) :=
  have := Fintype.ofFinite α
  ⟨constComputer ea (fun _ : Bool => ([] : List Bool)) f [] (fun _ => rfl)⟩

/-! ## Sanity: the real definition contains the two trivial languages -/

theorem empty_mem_PClass : (∅ : Set (List Bool)) ∈ PClass :=
  ⟨fun _ => false, const_polyTime _ false,
    fun x => iff_of_false (Set.notMem_empty x) Bool.false_ne_true⟩
theorem univ_mem_PClass : (Set.univ : Set (List Bool)) ∈ PClass :=
  ⟨fun _ => true, const_polyTime _ true, fun x => iff_of_true (Set.mem_univ x) rfl⟩

/-! ## Mutants: each is one plausible mistake; each collapses -/

/-- Mistake: the machine clause is left out of `InP`. -/
def InP_noMachine (L : Language Bool) : Prop :=
  ∃ f : List Bool → Bool, ∀ x, x ∈ L ↔ f x = true
theorem InP_noMachine_all (L : Language Bool) : InP_noMachine L := by
  classical
  exact ⟨fun x => decide (x ∈ L), fun _ => decide_eq_true_iff.symm⟩

/-- Mistake: the machine clause is left out of `InNP`. -/
def InNP_noMachine (L : Language Bool) : Prop :=
  ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
    ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true
theorem InNP_noMachine_all (L : Language Bool) : InNP_noMachine L := by
  classical
  exact ⟨fun p => decide (p.1 ∈ L), 0, fun _ =>
    ⟨fun h => ⟨[], Nat.zero_le _, decide_eq_true_iff.2 h⟩,
      fun ⟨_, _, hw⟩ => decide_eq_true_iff.1 hw⟩⟩

/-- Mistake: "if and only if" weakened to "if". -/
def InP_onlyIf (L : Language Bool) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime listBoolEnc.encode encodingBoolBool.encode f) ∧
    ∀ x, x ∈ L → f x = true
theorem InP_onlyIf_all (L : Language Bool) : InP_onlyIf L :=
  ⟨fun _ => true, const_polyTime _ true, fun _ _ => rfl⟩

/-- Mistake: the decider is chosen separately for each input. -/
def InP_perInput (L : Language Bool) : Prop :=
  ∀ x, ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime listBoolEnc.encode encodingBoolBool.encode f) ∧
    (x ∈ L ↔ f x = true)
theorem InP_perInput_all (L : Language Bool) : InP_perInput L := by
  classical
  exact fun x => ⟨fun _ => decide (x ∈ L), const_polyTime _ _, decide_eq_true_iff.symm⟩

/-- Mistake: the verifier is chosen separately for each input. -/
def InNP_perInput (L : Language Bool) : Prop :=
  ∃ q : Polynomial ℕ, ∀ x, ∃ V : List Bool × List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime pairEnc.encode encodingBoolBool.encode V) ∧
    (x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true)
theorem InNP_perInput_all (L : Language Bool) : InNP_perInput L := by
  classical
  exact ⟨0, fun x => ⟨fun _ => decide (x ∈ L), const_polyTime _ _,
    ⟨fun h => ⟨[], Nat.zero_le _, decide_eq_true_iff.2 h⟩,
      fun ⟨_, _, hw⟩ => decide_eq_true_iff.1 hw⟩⟩⟩

/-- Mistake: an output encoding that forgets the answer. -/
def InP_forgetfulOutput (L : Language Bool) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime listBoolEnc.encode
      (fun _ : Bool => ([] : List Bool)) f) ∧
    ∀ x, x ∈ L ↔ f x = true
theorem InP_forgetfulOutput_all (L : Language Bool) : InP_forgetfulOutput L := by
  classical
  exact ⟨fun x => decide (x ∈ L), forgetful_polyTime _ _, fun _ => decide_eq_true_iff.symm⟩

/-- Mistake: an input encoding that sends every input to the same word. It collapses to the two
trivial languages, because a machine's output is determined by its input (determinism). -/
def InP_mergedInput (L : Language Bool) : Prop :=
  ∃ f : List Bool → Bool,
    Nonempty (Turing.TM2ComputableInPolyTime (fun _ : List Bool => ([] : List Bool))
      encodingBoolBool.encode f) ∧
    ∀ x, x ∈ L ↔ f x = true
theorem InP_mergedInput_iff (L : Language Bool) :
    InP_mergedInput L ↔ (∀ x, x ∉ L) ∨ (∀ x, x ∈ L) := by
  constructor
  · rintro ⟨f, ⟨M⟩, hf⟩
    rcases em (∃ x, x ∈ L) with ⟨x, hx⟩ | h
    · exact .inr fun y => (hf y).2 ((mergedInput_const M y x).trans ((hf x).1 hx))
    · exact .inl fun x hx => h ⟨x, hx⟩
  · rintro (h | h)
    · exact ⟨fun _ => false, const_polyTime _ false,
        fun x => iff_of_false (h x) Bool.false_ne_true⟩
    · exact ⟨fun _ => true, const_polyTime _ true, fun x => iff_of_true (h x) rfl⟩

end PNP.Mutants
