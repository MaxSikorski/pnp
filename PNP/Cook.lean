/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Computability.Language
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

/-!
# Cook's P vs NP statement, in his own machine model

Our `PvsNP` (`Basic.lean`) uses Mathlib's multi-stack machines over bit strings. Cook's official
Clay description ("The P versus NP Problem", 2000) uses a different, older model. This file writes
his model down as literally as Lean allows, so that later files can prove the two statements are
the same. Cook's definitions, in his order:

* **Turing machine.** A finite state control and a read/write head on an infinite tape of squares.
  Each square holds one symbol of a finite tape alphabet `Γ` that contains a blank. The input
  alphabet `Σ` is a subset of `Γ` without the blank. The states are a finite set `Q` with a start
  state and two halting states, accept and reject.
* **Start.** The input is written on adjacent squares, every other square is blank, the head is on
  the leftmost input symbol, the state is the start state.
* **Step.** From the state and the scanned symbol, the transition function `δ` prints a symbol on
  the scanned square, moves the head one square left or right, and picks the next state. The
  computation halts when it enters accept or reject; `M` accepts `w` if it halts in accept.
* **Time.** `t_M(w)` is the number of steps on input `w`; `T_M(n)` is the largest `t_M(w)` over
  inputs of length `n`. `M` runs in polynomial time if for some `k`, `T_M(n) ≤ n^k + k` for all
  `n`. **P** is the set of languages `L(M)` of such machines.
* **NP.** A checking relation is `R ⊆ Σ* × Σ₁*` for finite alphabets `Σ`, `Σ₁`. Its language is
  `L_R = {w#y | R(w, y)}` over `Σ ∪ Σ₁ ∪ {#}`, `#` not in `Σ`. `R` is polynomial-time if
  `L_R ∈ P`. `L ⊆ Σ*` is in **NP** if for some `k` and some polynomial-time checking relation `R`,
  `w ∈ L ↔ ∃ y, |y| ≤ |w|^k ∧ R(w, y)`.
* **The question.** Does P = NP?

Modelling choices:
1. The tape is two-way infinite (cells are integers); Cook says only "an infinite tape". A
   one-way tape gives the same P by the standard simulation; that is NOT proved here.
2. `Σ ⊆ Γ \ {blank}` is an injection `S ↪ Γ` that never hits the blank.
3. A halted machine stays put: `step` is the identity on accept and reject, and `δ` is total but
   ignored there. So "halted within `t` steps" and "halted at step `t`" agree
   (`runsInPolyTime_iff`), and `lang` does not depend on which halted step we look at
   (`mem_lang_iff_of_halted`).
4. `Σ ∪ Σ₁ ∪ {#}` is the disjoint type `Option (S ⊕ S₁)`, `none` = `#`. This is a RESTRICTION:
   Cook only asks `# ∉ Σ`, so `Σ₁` may share letters with `Σ` or contain `#`. Our NP is his NP with
   `Σ₁` disjoint from `Σ ∪ {#}`. Ours ⊆ his is a renaming; his ⊆ ours maps the letters of a word
   into his alphabet and checks that the word has the shape `w#y`. That the two NPs agree is
   proved in `CookNPBroad.lean` (`NP_eq_NPBroad`).
5. Lean has `0 ^ 0 = 1`, so on the empty input with `k = 0` the clock is `1` step.
   Over a non-empty alphabet the `+ k` matters (`CookSanity.lean`, `P_ne_PNoK`).
6. Alphabets live in `Type` (universe 0), and "every finite alphabet" is `[Finite S]`. Dropping
   `Finite` changes nothing (`PvsNP_iff_forall`): over an infinite `S` both classes are empty,
   since `Σ ⊆ Γ` and `Γ` is finite.
   We also allow alphabets of size 0 and 1, while Cook requires `|Σ| ≥ 2`; asking for every
   finite size is stronger. His literal form is `PvsNP_iff_literal` (`CookMain.lean`). Over a
   one-letter alphabet `P S = NP S` is a different-looking question (tally languages), so `PvsNP`
   is the statement for every alphabet at once; that it is equivalent to the bit-string version
   is proved in `CookMain.lean` (`PvsNP_iff`).
7. For the empty input Cook's "leftmost input symbol" does not exist; the head starts on cell 0,
   reading a blank (every cell of an all-blank tape looks the same).
8. The start state may itself be accept or reject (the machine halts after 0 steps). Cook's prose
   lists them separately but does not forbid this; such a machine can be padded to halt in 1 step,
   within `n^1 + 1`, so P does not change (not proved here).

Later files prove `P S` and `NP S` equal to cslib-frontier's classes and our statement equal to
Cook's, with the standard axioms only: `mem_P_iff_cslib` (`CookP.lean`), and `mem_NP_iff_cslib`,
`PvsNP_iff`, `PvsNP_iff_broad` and `PvsNP_iff_literal` (`CookMain.lean`). This file only states
Cook's definitions and checks that they behave; nothing here says anything about whether P equals
NP.
-/

@[expose] public section

namespace PNP.Cook

/-- A deterministic one-tape Turing machine in Cook's sense, with input alphabet `S`. -/
structure TM (S : Type) where
  /-- The tape alphabet. -/
  Γ : Type
  [instFintypeΓ : Fintype Γ]
  [instDecEqΓ : DecidableEq Γ]
  /-- The blank symbol. -/
  blank : Γ
  /-- The input alphabet sits inside the tape alphabet ... -/
  input : S ↪ Γ
  /-- ... and does not contain the blank. -/
  input_ne_blank : ∀ a, input a ≠ blank
  /-- The states. -/
  Q : Type
  [instFintypeQ : Fintype Q]
  [instDecEqQ : DecidableEq Q]
  /-- Start state. -/
  q₀ : Q
  /-- Accepting halting state. -/
  accept : Q
  /-- Rejecting halting state. -/
  reject : Q
  accept_ne_reject : accept ≠ reject
  /-- From the state and the scanned symbol: next state, symbol to print, head move. -/
  δ : Q → Γ → Q × Γ × Turing.Dir

attribute [instance] TM.instFintypeΓ TM.instDecEqΓ TM.instFintypeQ TM.instDecEqQ

/-- A head move as a change of cell number. -/
def moveBy : Turing.Dir → ℤ
  | .left => -1
  | .right => 1

namespace TM

variable {S : Type} (M : TM S)

/-- A configuration: state, head position, and the whole two-way infinite tape. -/
structure Cfg where
  q : M.Q
  pos : ℤ
  tape : ℤ → M.Γ

/-- The starting tape: the input on cells `0 … n-1`, blank everywhere else. -/
def initTape (w : List S) : ℤ → M.Γ :=
  fun i => if 0 ≤ i then ((w.map M.input)[i.toNat]?).getD M.blank else M.blank

/-- Start: start state, head on cell `0` (the leftmost input symbol). -/
def init (w : List S) : M.Cfg := ⟨M.q₀, 0, M.initTape w⟩

/-- The machine has halted: it is in the accept or the reject state. -/
def Halted (c : M.Cfg) : Prop := c.q = M.accept ∨ c.q = M.reject

instance (c : M.Cfg) : Decidable (M.Halted c) := inferInstanceAs (Decidable (_ ∨ _))

/-- One step: print, move one square, change state. A halted configuration stays put. -/
def step (c : M.Cfg) : M.Cfg :=
  if M.Halted c then c else
    let r := M.δ c.q (c.tape c.pos)
    ⟨r.1, c.pos + moveBy r.2.2, Function.update c.tape c.pos r.2.1⟩

/-- The configuration after `t` steps on input `w`. -/
def run (w : List S) (t : ℕ) : M.Cfg := M.step^[t] (M.init w)

/-- `M` accepts `w`: the computation enters the accept state. -/
def Accepts (w : List S) : Prop := ∃ t, (M.run w t).q = M.accept

/-- Cook's `L(M)`. -/
def lang : Language S := {w | M.Accepts w}

/-- Cook's `t_M(w) ≤ t`: the computation on `w` halts within `t` steps. -/
def HaltsWithin (w : List S) (t : ℕ) : Prop := ∃ t' ≤ t, M.Halted (M.run w t')

/-- Cook: `T_M(n) ≤ n^k + k` for every `n`, i.e. every input of length `n` halts within
`n^k + k` steps. -/
def RunsInPolyTime : Prop := ∃ k : ℕ, ∀ w : List S, M.HaltsWithin w (w.length ^ k + k)

end TM

/-- Cook's class P over the alphabet `S`. -/
def P (S : Type) : Set (Language S) := {L | ∃ M : TM S, M.RunsInPolyTime ∧ M.lang = L}

/-- Cook's `L_R = {w#y | R(w, y)}` over `Σ ∪ Σ₁ ∪ {#}`, written `Option (S ⊕ S₁)` with
`none` = `#`. -/
def checkLang {S S₁ : Type} (R : List S → List S₁ → Prop) : Language (Option (S ⊕ S₁)) :=
  {u | ∃ w y, R w y ∧ u = w.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)}

/-- Cook's class NP over `S`: some finite certificate alphabet `S₁`, some checking relation `R`
with `L_R ∈ P`, and some `k`, with `w ∈ L ↔ ∃ y, |y| ≤ |w|^k ∧ R(w, y)`. -/
def NP (S : Type) : Set (Language S) :=
  {L | ∃ (S₁ : Type) (_ : Finite S₁) (R : List S → List S₁ → Prop) (k : ℕ),
    checkLang R ∈ P (Option (S ⊕ S₁)) ∧
    ∀ w, w ∈ L ↔ ∃ y : List S₁, y.length ≤ w.length ^ k ∧ R w y}

/-- Cook's question, over every finite alphabet. -/
def PvsNP : Prop := ∀ (S : Type) [Finite S], P S = NP S

/-! ## Basic facts: halting absorbs, the language is well defined -/

namespace TM

variable {S : Type} {M : TM S}

theorem step_of_halted {c : M.Cfg} (h : M.Halted c) : M.step c = c := by
  simp [step, h]

theorem step_of_not_halted {c : M.Cfg} (h : ¬ M.Halted c) :
    M.step c = ⟨(M.δ c.q (c.tape c.pos)).1, c.pos + moveBy (M.δ c.q (c.tape c.pos)).2.2,
      Function.update c.tape c.pos (M.δ c.q (c.tape c.pos)).2.1⟩ := by
  simp [step, h]

@[simp] theorem run_zero (w : List S) : M.run w 0 = M.init w := rfl

theorem run_succ (w : List S) (t : ℕ) : M.run w (t + 1) = M.step (M.run w t) :=
  Function.iterate_succ_apply' _ _ _

/-- Once halted, the configuration never changes. -/
theorem run_eq_of_halted {w : List S} {t t' : ℕ} (h : M.Halted (M.run w t)) (ht : t ≤ t') :
    M.run w t' = M.run w t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => rfl
  | succ d ih => rw [← Nat.add_assoc, run_succ, ih (Nat.le_add_right _ _), step_of_halted h]

theorem halted_mono {w : List S} {t t' : ℕ} (h : M.Halted (M.run w t)) (ht : t ≤ t') :
    M.Halted (M.run w t') := by
  rw [run_eq_of_halted h ht]; exact h

/-- Accept absorbs. -/
theorem accept_absorbs {w : List S} {t t' : ℕ} (h : (M.run w t).q = M.accept) (ht : t ≤ t') :
    (M.run w t').q = M.accept := by
  rw [run_eq_of_halted (Or.inl h) ht]; exact h

/-- Reject absorbs. -/
theorem reject_absorbs {w : List S} {t t' : ℕ} (h : (M.run w t).q = M.reject) (ht : t ≤ t') :
    (M.run w t').q = M.reject := by
  rw [run_eq_of_halted (Or.inr h) ht]; exact h

theorem mem_lang {w : List S} : w ∈ M.lang ↔ M.Accepts w := Iff.rfl

/-- The language is well defined: at any step where `M` has halted, `w ∈ L(M)` exactly when
that halting state is accept. -/
theorem mem_lang_iff_of_halted {w : List S} {t : ℕ} (h : M.Halted (M.run w t)) :
    w ∈ M.lang ↔ (M.run w t).q = M.accept := by
  constructor
  · rintro ⟨t', ht'⟩
    rcases le_total t' t with hle | hle
    · exact accept_absorbs ht' hle
    · rwa [run_eq_of_halted h hle] at ht'
  · exact fun hq => ⟨t, hq⟩

/-- A word that reaches reject is never accepted. -/
theorem notMem_lang_of_reject {w : List S} {t : ℕ} (h : (M.run w t).q = M.reject) :
    w ∉ M.lang := by
  rw [mem_lang_iff_of_halted (Or.inr h), h]
  exact fun e => M.accept_ne_reject e.symm

/-- "Halts within `n^k + k` steps" is the same as "has halted at step `n^k + k`". -/
theorem runsInPolyTime_iff :
    M.RunsInPolyTime ↔ ∃ k : ℕ, ∀ w : List S, M.Halted (M.run w (w.length ^ k + k)) :=
  ⟨fun ⟨k, h⟩ => ⟨k, fun w => let ⟨_, hle, ht⟩ := h w; halted_mono ht hle⟩,
    fun ⟨k, h⟩ => ⟨k, fun w => ⟨_, le_rfl, h w⟩⟩⟩

/-- A machine's input alphabet is finite (it sits inside the finite tape alphabet). -/
theorem finite_input (M : TM S) : Finite S := Finite.of_injective M.input M.input.injective

end TM

/-! ## The finiteness hypothesis in `PvsNP` is harmless -/

theorem P_eq_empty_of_infinite (S : Type) [Infinite S] : P S = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨M, _, _⟩ => by
    have := M.finite_input; exact not_finite S

theorem NP_eq_empty_of_infinite (S : Type) [Infinite S] : NP S = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨S₁, _, _, _, hR, _⟩ => by
    rw [P_eq_empty_of_infinite] at hR; exact hR

/-- Cook's question over every type is the same as over every finite type. -/
theorem PvsNP_iff_forall : PvsNP ↔ ∀ S : Type, P S = NP S :=
  ⟨fun h S => (finite_or_infinite S).elim (fun _ => h S)
      (fun _ => by rw [P_eq_empty_of_infinite, NP_eq_empty_of_infinite]),
    fun h S _ => h S⟩

/-! ## The clock lemma

Any polynomial clock `c * (n + 1) ^ d` fits under Cook's `n^k + k`. Later steps use it to turn
library time bounds into Cook's form. -/

theorem exists_pow_add (c d : ℕ) : ∃ k : ℕ, ∀ n : ℕ, c * (n + 1) ^ d ≤ n ^ k + k := by
  refine ⟨c * 2 ^ d + (c + 2 * d), fun n => ?_⟩
  generalize hA : c * 2 ^ d = A
  rcases Nat.lt_or_ge n 2 with hn | hn
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · simp only [zero_add, one_pow, mul_one]
      exact le_trans (by omega : c ≤ A + (c + 2 * d)) (Nat.le_add_left _ _)
    · simp only [Nat.reduceAdd, one_pow]; omega
  · have h1 : n + 1 ≤ n ^ 2 := by
      have := Nat.mul_le_mul_right n hn; rw [sq]; omega
    have h2 : (n + 1) ^ d ≤ n ^ (2 * d) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left h1 d
    have h3 : c ≤ n ^ c := (Nat.lt_pow_self (by omega)).le
    calc c * (n + 1) ^ d ≤ n ^ c * n ^ (2 * d) := Nat.mul_le_mul h3 h2
      _ = n ^ (c + 2 * d) := (pow_add _ _ _).symm
      _ ≤ n ^ (A + (c + 2 * d)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := Nat.le_add_right _ _

end PNP.Cook
