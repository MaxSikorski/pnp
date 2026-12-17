/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Cook
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives

/-!
# Cook's P sits inside cslib-frontier's P (bridge step S1)

Every language that one of Cook's one-tape machines decides within `n^k + k` steps
(`Cook.P S`, `Cook.lean`) is in cslib-frontier's class P over the alphabet `S`, with a
natural letter-by-letter encoding of words: each letter by its rank in the alphabet, written in
unary (`encFinite S`, for one fixed enumeration of `S`), the word as a delimited list of those codes
(`encList`; the letter of rank `i` takes `2i + 1` bits). Encoded length is within a constant factor
of word length, so "polynomial in the encoded length" is "polynomial in `|w|`".

No machine is built by hand. The proof writes Cook's run as a loop of a poly-time step function
and lets cslib-frontier's step calculus certify it:

* the state of the loop is a pair (state of `M`, tape), the tape a cslib `BiTape` over `M.Γ`
  whose unwritten cells (`none`) stand for Cook's blank;
* one step of the loop is one step of `M` (`simStep`); it is poly-time because it splits on the
  finitely many (state, scanned symbol) pairs and then does a fixed tape action;
* the loop runs `|w|^k + k` times, a count that is itself poly-time to compute. Each step adds at
  most one tape cell, giving a polynomial bound on the encoded size of every reachable state;
* the answer is "is the final state `accept`?".

`run_sim` shows the loop tracks Cook's run step for step, so the loop's answer is Cook's answer.

This is one direction (Cook's P ⊆ cslib's P). The other is steps S2–S6, and `CookP.lean` puts
the two together (`mem_P_iff_cslib`). Nothing here says anything about whether P equals NP.
-/

@[expose] public section

namespace PNP.Cook

open Turing.MultiTapeTM Cslib.Encoding Cslib.Turing

variable {S : Type} (M : TM S)

private abbrev SimCfg := M.Q × BiTape M.Γ

private def simInit (w : List S) : SimCfg M :=
  (M.q₀, BiTape.mk₁ (w.map M.input))

/-- The transition depends only on the state and scanned symbol. -/
private def simBranch (tag : M.Q × Option M.Γ) (s : SimCfg M) : SimCfg M :=
  if tag.1 = M.accept ∨ tag.1 = M.reject then s else
    let r := M.δ tag.1 (tag.2.getD M.blank)
    (r.1, (s.2.write (some r.2.1)).move r.2.2)

private def simStep (s : SimCfg M) : SimCfg M :=
  simBranch M (s.1, s.2.head) s

/-- Read a cell at a signed offset from the head. Offset `-1` reads index `0` of the left stack. -/
private def view (T : BiTape M.Γ) : ℤ → M.Γ
  | .ofNat 0 => T.head.getD M.blank
  | .ofNat (n + 1) => (T.right.read n).getD M.blank
  | .negSucc n => (T.left.read n).getD M.blank

private theorem view_write (T : BiTape M.Γ) (a : M.Γ) (i : ℤ) :
    view M (T.write (some a)) i = if i = 0 then a else view M T i := by
  cases i with
  | ofNat n =>
    cases n <;> simp [view, BiTape.write]
    omega
  | negSucc n => simp [view, BiTape.write]

/-- A right move makes the old cell at offset `i + 1` the new cell at offset `i`. -/
private theorem view_move (T : BiTape M.Γ) (d : Turing.Dir) (i : ℤ) :
    view M (T.move d) i = view M T (moveBy d + i) := by
  cases d with
  | left =>
    cases i with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n =>
        have h : moveBy .left + Int.ofNat (n + 1) = Int.ofNat n := by
          change -1 + ((n + 1 : ℕ) : ℤ) = (n : ℤ)
          omega
        rw [h]
        cases n <;> simp [view, BiTape.move, BiTape.moveLeft]
    | negSucc n =>
      have h : moveBy .left + Int.negSucc n = Int.negSucc (n + 1) := by
        simp only [moveBy]; omega
      simp [h, view, BiTape.move, BiTape.moveLeft]
  | right =>
    cases i with
    | ofNat n =>
      have h : moveBy .right + Int.ofNat n = Int.ofNat (n + 1) := by
        change 1 + (n : ℤ) = ((n + 1 : ℕ) : ℤ)
        omega
      rw [h]
      cases n <;> simp [view, BiTape.move, BiTape.moveRight]
    | negSucc n =>
      cases n with
      | zero => simp [view, moveBy, BiTape.move, BiTape.moveRight]
      | succ n =>
        have h : moveBy .right + Int.negSucc (n + 1) = Int.negSucc n := by
          simp only [moveBy]; omega
        simp [h, view, BiTape.move, BiTape.moveRight]

private theorem view_mk₁ (l : List M.Γ) (i : ℤ) :
    view M (BiTape.mk₁ l) i = if 0 ≤ i then l[i.toNat]?.getD M.blank else M.blank := by
  cases i with
  | ofNat n =>
    cases n <;> cases l <;> simp [view, BiTape.mk₁, BiTape.nil]
    omega
  | negSucc n => cases l <;> simp [view, BiTape.mk₁, BiTape.nil]

private def Sim (c : M.Cfg) (s : SimCfg M) : Prop :=
  c.q = s.1 ∧ ∀ i, c.tape (c.pos + i) = view M s.2 i

private theorem sim_init (w : List S) : Sim M (M.init w) (simInit M w) := by
  refine ⟨rfl, fun i => ?_⟩
  simpa only [TM.init, simInit, TM.initTape, zero_add] using
    (view_mk₁ M (w.map M.input) i).symm

private theorem sim_step {c : M.Cfg} {s : SimCfg M} (h : Sim M c s) :
    Sim M (M.step c) (simStep M s) := by
  obtain ⟨hq, htape⟩ := h
  have hhalt : M.Halted c ↔ s.1 = M.accept ∨ s.1 = M.reject := by
    simp only [TM.Halted, hq]
  by_cases hc : M.Halted c
  · rw [TM.step_of_halted hc, simStep, simBranch, ite_eq_left (hhalt.mp hc)]
    exact ⟨hq, htape⟩
  · have hhead : c.tape c.pos = s.2.head.getD M.blank := by
      simpa only [add_zero, view] using htape 0
    rw [TM.step_of_not_halted hc, simStep, simBranch, ite_eq_right (mt hhalt.mpr hc), hq, hhead]
    refine ⟨rfl, fun i => ?_⟩
    let r := M.δ s.1 (s.2.head.getD M.blank)
    change Function.update c.tape c.pos r.2.1 (c.pos + moveBy r.2.2 + i) =
      view M ((s.2.write (some r.2.1)).move r.2.2) i
    rw [add_assoc, view_move, view_write]
    by_cases hi : moveBy r.2.2 + i = 0
    · simp [hi]
    · rw [ite_eq_right hi, Function.update_of_ne (by omega), htape]

private theorem run_sim (w : List S) (t : ℕ) :
    Sim M (M.run w t) ((simStep M)^[t] (simInit M w)) := by
  induction t with
  | zero => exact sim_init M w
  | succ t ih => rw [TM.run_succ, Function.iterate_succ_apply']; exact sim_step M ih

private noncomputable abbrev encSim : SimCfg M ↪ List Bool :=
  encProd (encFinite M.Q) (encBiTape (encFinite M.Γ))

open ComputableInPolyTime

private theorem simInit_poly [Finite S] :
    ComputableInPolyTime (simInit M) (encList (encFinite S)) (encSim M) :=
  (const M.q₀).prod ((biTape_mk₁ (encFinite M.Γ)).comp (map (of_finite M.input)))

private theorem simStep_poly : ComputableInPolyTime (simStep M) (encSim M) (encSim M) := by
  have hq := fst (encFinite M.Q) (encBiTape (encFinite M.Γ))
  have ht := snd (encFinite M.Q) (encBiTape (encFinite M.Γ))
  unfold simStep
  apply finite_cases (htag := hq.prod ((biTape_head (encFinite M.Γ)).comp ht))
  intro tag
  unfold simBranch
  by_cases h : tag.1 = M.accept ∨ tag.1 = M.reject
  · simp only [h, ite_true]
    exact id'
  · simp only [h, ite_false]
    let r := M.δ tag.1 (tag.2.getD M.blank)
    change ComputableInPolyTime (fun s : SimCfg M => (r.1, (s.2.write (some r.2.1)).move r.2.2))
      (encSim M) (encSim M)
    have hwrite := biTape_write ht (const (some r.2.1))
    cases r.2.2
    · simp only [BiTape.move]
      exact (const r.1).prod ((biTape_moveLeft (encFinite M.Γ)).comp hwrite)
    · simp only [BiTape.move]
      exact (const r.1).prod ((biTape_moveRight (encFinite M.Γ)).comp hwrite)

private theorem simStep_space (s : SimCfg M) :
    (simStep M s).2.spaceUsed ≤ s.2.spaceUsed + 1 := by
  unfold simStep simBranch
  split
  · exact Nat.le_succ _
  · simpa only [BiTape.spaceUsed_write] using
      BiTape.spaceUsed_move (s.2.write (some (M.δ s.1 (s.2.head.getD M.blank)).2.1))
        (M.δ s.1 (s.2.head.getD M.blank)).2.2

private theorem simRun_space (w : List S) (t : ℕ) :
    ((simStep M)^[t] (simInit M w)).2.spaceUsed ≤ max 1 w.length + t := by
  induction t with
  | zero => simp [simInit, BiTape.spaceUsed_mk₁]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc]
    exact (simStep_space M _).trans (Nat.add_le_add_right ih 1)

private def clock (k : ℕ) (w : List S) : ℕ := w.length ^ k + k

private theorem clock_poly [Finite S] (k : ℕ) :
    ComputableInPolyTime (clock (S := S) k) (encList (encFinite S)) encUnary := by
  let p : Polynomial ℕ := Polynomial.X ^ k + Polynomial.C k
  have hp : p.eval ∘ (List.length : List S → ℕ) = clock k := by
    funext w
    simp only [p, clock, Function.comp_apply, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
  rw [← hp]
  exact (unary_eval p).comp (length_list (encFinite S))

private theorem simRun_poly [Finite S] (k : ℕ) :
    ComputableInPolyTime (fun w => (simStep M)^[clock k w] (simInit M w))
      (encList (encFinite S)) (encSim M) := by
  let qBound := 2 * Nat.card M.Q + 1
  let cellBound := 4 * (Nat.card M.Γ + 2)
  have hlength := (length_list (encFinite S)).polyBounded
  have hclock := (clock_poly (S := S) k).polyBounded
  refine iterate (clock_poly k) (simInit_poly M) (simStep_poly M)
    ((PolyBounded.const qBound).add ((PolyBounded.const cellBound).mul
      (((PolyBounded.const 1).add hlength).add hclock))) ?_
  intro w t ht
  let s := (simStep M)^[t] (simInit M w)
  have hspace : s.2.spaceUsed ≤ 1 + w.length + clock k w := by
    have hs := simRun_space M w t
    change s.2.spaceUsed ≤ max 1 w.length + t at hs
    omega
  have hq := (length_encFinite_lt s.1).le
  have htape := length_encBiTape_le (encFinite M.Γ) s.2
    (fun a => (length_encFinite_lt a).le)
  have hsize := htape.trans (Nat.mul_le_mul_left cellBound hspace)
  change (encSim M s).length ≤ qBound + cellBound * (1 + w.length + clock k w)
  rw [encSim, length_encProd]
  unfold qBound
  omega

/-- **Bridge step S1.** Cook's P over a finite alphabet `S` is inside cslib-frontier's P, with
words encoded letter by letter (`encList (encFinite S)`). -/
theorem P_subset_cslibP (S : Type) [Finite S] :
    ∀ L ∈ P S, (L : Set (List S)) ∈ Cslib.Complexity.P (encList (encFinite S)) := by
  rintro L ⟨M, hM, rfl⟩
  obtain ⟨k, hk⟩ := TM.runsInPolyTime_iff.mp hM
  have hans : ComputableInPolyTime (fun q : M.Q => decide (q = M.accept)) (encFinite M.Q)
      encBool := of_finite _
  refine ⟨fun w => decide (((simStep M)^[clock k w] (simInit M w)).1 = M.accept),
    (hans.comp (fst (encFinite M.Q) (encBiTape (encFinite M.Γ)))).comp (simRun_poly M k), ?_⟩
  intro w
  change w ∈ M.lang ↔ _
  rw [decide_eq_true_eq, ← (run_sim M w (clock k w)).1]
  exact TM.mem_lang_iff_of_halted (hk w)

end PNP.Cook
