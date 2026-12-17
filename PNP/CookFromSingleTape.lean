/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Cook
public import PNP.SingleTapeDecider
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Foundations.Data.BiTape

/-!
# A one-tape decider gives one of Cook's machines (bridge step S6)

cslib's one-tape machines (`SingleTapeTM`) differ from Cook's (`Cook.TM`): their blank is `none`,
they may stay in place, they halt by moving to no state, and a decider answers by the symbol
under its head (`DecidesByHeadInTime`). This file proves `mem_P_of_decidesByHeadInTime`: if such
a machine decides `L` within a polynomially bounded time `T`, reading the letters of `S` through
an injective map `ι`, then `L` is in Cook's class P.

The proof builds one Cook machine that copies the cslib machine step by step:

* tape alphabet `Option Symbol` with blank `none`; an input letter `a` is written `some (ι a)`,
  never the blank, and `ι` injective makes this an embedding, as Cook's input alphabet needs;
* states: a copy of each cslib state; a bounce copy for stay moves (Cook's head moves every step,
  so a stay becomes a step right, then a step back left); a check state; accept and reject;
* when the cslib machine halts, the check state reads the cell under the head and enters accept
  exactly when it holds `yes`, reject otherwise.

A Cook configuration tracks a cslib one when the states match and the Cook tape, seen from the
Cook head, is the cslib tape seen from its head (cslib-frontier's `BiTape.Represents`). One cslib
step is one or two Cook steps, so a cslib run of at most `T n` steps, plus the check, takes at
most `2 T n + 1` Cook steps; `polynomiallyBounded_iff_le` and `exists_pow_add` turn that into
Cook's `n^k + k`.

Proved here (2026-12-08), with no gaps and only the standard three axioms. Not proved here:
that every language in cslib-frontier's P has such a one-tape decider; that is step S5
(`CslibToSingleTape.lean`), and S7 (`CookP.lean`) joins the two into cslib's P inside Cook's P.
Nothing here is about NP. Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing Cslib.Turing

/-! ### Tapes seen from the head

`T.Represents f p`: the cslib tape `T`, read at offset `i` from its head, is the cell `p + i` of
the Cook tape `f`. Writing and moving keep this relation. -/

/-- Writing under the head is updating the Cook tape at the head. -/
private theorem represents_write {Symbol : Type} {T : BiTape Symbol} {f : ℤ → Option Symbol}
    {p : ℤ} (h : T.Represents f p) (a : Option Symbol) :
    (T.write a).Represents (Function.update f p a) p := by
  intro i
  rw [BiTape.read_write, Function.update_apply]
  by_cases hi : i = 0
  · simp [hi]
  · rw [ite_eq_right hi, ite_eq_right (by omega), h i]

/-- Moving the head is moving the Cook head by one cell. -/
private theorem represents_move {Symbol : Type} {T : BiTape Symbol} {f : ℤ → Option Symbol}
    {p : ℤ} (h : T.Represents f p) (d : Dir) : (T.move d).Represents f (p + moveBy d) := by
  intro i
  cases d
  · rw [BiTape.move, BiTape.read_moveLeft, h]; congr 1; simp only [moveBy]; omega
  · rw [BiTape.move, BiTape.read_moveRight, h]; congr 1; simp only [moveBy]; omega

/-- Rewrite the Cook tape and head position of a `Represents` fact. -/
private theorem represents_of_eq {Symbol : Type} {T : BiTape Symbol} {f g : ℤ → Option Symbol}
    {p p' : ℤ} (h : T.Represents f p) (hf : f = g) (hp : p = p') : T.Represents g p' :=
  hf ▸ hp ▸ h

/-! ### The simulating Cook machine -/

section Simulation

variable {S Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (tm : SingleTapeTM Symbol)
  (yes : Symbol)

/-- States of the simulating machine. `inl (some q, false)` runs `tm` in state `q`;
`inl (none, false)` is the check state, entered when `tm` halts; `inl (q, true)` finishes a stay
move (it steps back left, then goes on as `inl (q, false)`); `inr true` and `inr false` are
accept and reject. -/
private abbrev SimQ := Option tm.State × Bool ⊕ Bool

open Classical in
/-- The simulating machine's transition function. A move of `tm` is copied; a stay is a step
right followed by a step back left from a bounce state; the check state accepts exactly when it
reads `yes`. -/
private noncomputable def simδ : SimQ tm → Option Symbol → SimQ tm × Option Symbol × Dir
  | .inl (some q, false), a =>
    (.inl ((tm.tr q a).2, (tm.tr q a).1.movement.isNone), (tm.tr q a).1.symbol,
      (tm.tr q a).1.movement.getD .right)
  | .inl (none, false), a => (if a = some yes then .inr true else .inr false, a, .right)
  | .inl (q, true), a => (.inl (q, false), a, .left)
  | .inr b, a => (.inr b, a, .right)

/-- The Cook machine that simulates `tm`: tape alphabet `Option Symbol` with blank `none`, input
letters written as `some (ι a)`. -/
private noncomputable def simTM {ι : S → Symbol} (hι : Function.Injective ι) : TM S where
  Γ := Option Symbol
  instDecEqΓ := Classical.decEq _
  blank := none
  input := ⟨fun a => some (ι a), (Option.some_injective _).comp hι⟩
  input_ne_blank _ := Option.some_ne_none _
  Q := SimQ tm
  instDecEqQ := Classical.decEq _
  q₀ := .inl (some tm.q₀, false)
  accept := .inr true
  reject := .inr false
  accept_ne_reject := by simp
  δ := simδ tm yes

variable {tm yes} {ι : S → Symbol} {hι : Function.Injective ι}

/-- A Cook configuration tracks a cslib configuration: the same state of `tm` (the check state
once `tm` has halted), and the same tape as seen from the head. -/
private def Sim (c : tm.Cfg) (d : (simTM tm yes hι).Cfg) : Prop :=
  d.q = (Sum.inl (c.state, false) : SimQ tm) ∧ c.BiTape.Represents d.tape d.pos

/-- Only accept and reject halt. -/
private theorem not_halted {d : (simTM tm yes hι).Cfg} {x : Option tm.State × Bool}
    (h : d.q = (Sum.inl x : SimQ tm)) : ¬ (simTM tm yes hι).Halted d := by
  rintro (h' | h') <;> rw [h] at h' <;> cases h'

/-- One Cook step from a running (non-halted) state, given the transition it takes. -/
private theorem step_eq {d : (simTM tm yes hι).Cfg} {x : Option tm.State × Bool}
    (hq : d.q = (Sum.inl x : SimQ tm)) {q' : SimQ tm} {a : Option Symbol} {dr : Dir}
    (hδ : (simTM tm yes hι).δ d.q (d.tape d.pos) = (q', a, dr)) :
    (simTM tm yes hι).step d = ⟨q', d.pos + moveBy dr, Function.update d.tape d.pos a⟩ := by
  rw [TM.step_of_not_halted (not_halted hq), hδ]

/-- The start configurations match. -/
private theorem sim_init (w : List S) :
    Sim (tm.initCfg (w.map ι)) ((simTM tm yes hι).init w) := by
  refine ⟨rfl, fun i => ?_⟩
  change (BiTape.mk₁ (w.map ι)).read i = (simTM tm yes hι).initTape w (0 + i)
  rw [BiTape.read_mk₁, zero_add, TM.initTape]
  split_ifs
  · rw [List.getElem?_map, List.getElem?_map]
    cases w[i.toNat]? <;> rfl
  · rfl

/-- The transition from a bounce state: step back left, keep the scanned symbol. -/
private theorem δ_bounce (q : Option tm.State) (a : Option Symbol) :
    (simTM tm yes hι).δ (Sum.inl (q, true)) a = (Sum.inl (q, false), a, .left) := by
  cases q <;> rfl

/-- One step of `tm` is one or two steps of the Cook machine. -/
private theorem sim_step {c c' : tm.Cfg} (hstep : tm.step c = some c')
    {d : (simTM tm yes hι).Cfg} (hs : Sim c d) :
    ∃ j ≤ 2, Sim c' ((simTM tm yes hι).step^[j] d) := by
  obtain ⟨_ | q, T⟩ := c
  · simp at hstep
  obtain ⟨hq, hT⟩ := hs
  have h0 : T.head = d.tape d.pos := by simpa using hT 0
  have hc' : c' = ⟨(tm.tr q T.head).2,
      (T.write (tm.tr q T.head).1.symbol).optionMove (tm.tr q T.head).1.movement⟩ :=
    (Option.some.inj hstep).symm
  have hδ : (simTM tm yes hι).δ d.q (d.tape d.pos) =
      (Sum.inl ((tm.tr q T.head).2, (tm.tr q T.head).1.movement.isNone),
        (tm.tr q T.head).1.symbol, (tm.tr q T.head).1.movement.getD .right) := by
    rw [hq, ← h0]; rfl
  subst hc'
  generalize tm.tr q T.head = r at hδ ⊢
  obtain ⟨⟨wr, mv⟩, q''⟩ := r
  cases mv with
  | some dr =>
    refine ⟨1, by omega, ?_⟩
    rw [Function.iterate_one, step_eq hq hδ]
    exact ⟨rfl, represents_move (represents_write hT wr) dr⟩
  | none =>
    refine ⟨2, le_rfl, ?_⟩
    have h1 := step_eq hq hδ
    have hq₁ : ((simTM tm yes hι).step d).q = (Sum.inl (q'', true) : SimQ tm) := by
      rw [h1]; rfl
    have hδ₁ := δ_bounce (tm := tm) (yes := yes) (hι := hι) q''
      (((simTM tm yes hι).step d).tape ((simTM tm yes hι).step d).pos)
    rw [← hq₁] at hδ₁
    change Sim _ ((simTM tm yes hι).step ((simTM tm yes hι).step d))
    rw [step_eq hq₁ hδ₁, Function.update_eq_self, h1]
    exact ⟨rfl, represents_of_eq (represents_write hT wr) rfl (by simp [moveBy])⟩

/-- A run of `m` steps of `tm` is tracked within `2m` Cook steps. -/
private theorem sim_steps {x c : tm.Cfg} {m : ℕ}
    (h : Relation.RelatesInSteps tm.TransitionRelation x c m) {d : (simTM tm yes hι).Cfg}
    (hs : Sim x d) : ∃ t ≤ 2 * m, Sim c ((simTM tm yes hι).step^[t] d) := by
  induction h with
  | refl => exact ⟨0, Nat.zero_le _, hs⟩
  | tail _ _ n _ hstep ih =>
    obtain ⟨t, ht, hb⟩ := ih
    obtain ⟨j, hj, hb'⟩ := sim_step hstep hb
    refine ⟨j + t, by omega, ?_⟩
    rwa [Function.iterate_add_apply]

/-- Once `tm` has halted, one more Cook step (from the check state) halts, in accept exactly
when the cell under the head holds `yes`. -/
private theorem sim_halt {c : tm.Cfg} (hc : c.state = none) {d : (simTM tm yes hι).Cfg}
    (hs : Sim c d) : (simTM tm yes hι).Halted ((simTM tm yes hι).step d) ∧
      (((simTM tm yes hι).step d).q = (simTM tm yes hι).accept ↔ c.BiTape.head = some yes) := by
  obtain ⟨hq, hT⟩ := hs
  rw [hc] at hq
  have h0 : c.BiTape.head = d.tape d.pos := by simpa using hT 0
  by_cases hy : c.BiTape.head = some yes
  · have hδ : (simTM tm yes hι).δ d.q (d.tape d.pos) = (Sum.inr true, d.tape d.pos, .right) := by
      rw [hq, ← h0]
      simp [simTM, simδ, hy]
    rw [step_eq hq hδ]
    exact ⟨Or.inl rfl, iff_of_true rfl hy⟩
  · have hδ : (simTM tm yes hι).δ d.q (d.tape d.pos) = (Sum.inr false, d.tape d.pos, .right) := by
      rw [hq, ← h0]
      simp [simTM, simδ, hy]
    rw [step_eq hq hδ]
    exact ⟨Or.inr rfl, iff_of_false (fun e => Bool.false_ne_true (Sum.inr.inj e)) hy⟩

end Simulation

/-- **Bridge step S6.** A one-tape machine that decides `L` (answer under the head) within a
polynomially bounded time, reading letters through an injective map, gives a Cook machine for
`L`: `L ∈ Cook.P S`. -/
theorem mem_P_of_decidesByHeadInTime {S Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : SingleTapeTM Symbol) {ι : S → Symbol} (hι : Function.Injective ι) {L : Language S}
    {yes : Symbol} {T : ℕ → ℕ} (hT : Cslib.PolynomiallyBounded T)
    (h : tm.DecidesByHeadInTime ι L yes T) : L ∈ P S := by
  obtain ⟨a, e, hTa⟩ := Cslib.polynomiallyBounded_iff_le.mp hT
  obtain ⟨k, hk⟩ := exists_pow_add (2 * a + 1) e
  have key : ∀ w : List S, ∃ t ≤ 2 * T w.length,
      (simTM tm yes hι).Halted ((simTM tm yes hι).run w (t + 1)) ∧
      (w ∈ (simTM tm yes hι).lang ↔ w ∈ L) := by
    intro w
    obtain ⟨c, ⟨m, hm, hrun⟩, hc, hL⟩ := h w
    obtain ⟨t, ht, hs⟩ := sim_steps hrun (sim_init (tm := tm) (yes := yes) (hι := hι) w)
    have hh := sim_halt hc (d := (simTM tm yes hι).run w t) hs
    rw [← TM.run_succ] at hh
    exact ⟨t, by omega, hh.1, by rw [TM.mem_lang_iff_of_halted hh.1, hh.2, hL]⟩
  refine ⟨simTM tm yes hι, ⟨k, fun w => ?_⟩, Set.ext fun w => ?_⟩
  · obtain ⟨t, ht, hh, -⟩ := key w
    refine ⟨t + 1, ?_, hh⟩
    have h1 := hTa w.length
    have h2 := hk w.length
    have h3 : 1 ≤ (w.length + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  · obtain ⟨t, -, -, hw⟩ := key w
    exact hw

end PNP.Cook
