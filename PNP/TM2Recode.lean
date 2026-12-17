/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Basic

/-!
# Reading letters instead of their binary codes

A Mathlib stack machine `M` that reads its input as binary codes of letters (each letter `g`
written as the fixed-length bit word `code g`) can be wrapped into a machine `M'` that reads the
letters themselves. `M'` first copies its input onto a spare stack (which reverses it), then pops
that stack and pushes each letter's code onto `M`'s input stack (which reverses it back, so `M`'s
input reads in the right order), then jumps to `M`'s start and runs `M` unchanged. Both passes
take linear time, so polynomial time is preserved.

Main result:

* `recode_input`: if `f` is polynomial-time computable with the input encoded as
  `(ea a).flatMap code`, it is polynomial-time computable with the input encoded as `ea a`.
  On an input of `n` letters the wrapper takes `n + 1` steps per loop, then `M`'s own steps on
  `c * n` bits, so the time polynomial is `time.comp (C c * X) + 2 * X + 2`.

Why we need it: cslib-frontier's compiler from its multi-tape machines to Mathlib stack machines
only produces machines with a binary input alphabet, while our verifiers in `InNP` read the
three-letter pair encoding `pairEnc`.

Nothing here is about P vs NP.
-/

@[expose] public section

namespace PNP.TM2Recode

open Turing

/-! ## The wrapper machine -/

section Machine

variable (M : FinTM2) (G : Type)

/-- Stack alphabets of the wrapper: `M`'s stacks keep their alphabets; the two new stacks
`inr false` (the letters, as input) and `inr true` (spare) hold letters. -/
abbrev Γ' : M.K ⊕ Bool → Type
  | .inl k => M.Γ k
  | .inr _ => G

/-- The wrapper's statements. -/
abbrev Stmt' : Type := TM2.Stmt (Γ' M G) (M.Λ ⊕ Bool) (M.σ × Option G)

/-- The wrapper's configurations. -/
abbrev Cfg' : Type := TM2.Cfg (Γ' M G) (M.Λ ⊕ Bool) (M.σ × Option G)

variable {M G} in
/-- The wrapper's stacks, from `M`'s stacks `S`, the letter stack `a` and the spare stack `b`. -/
def stk' (S : ∀ k, List (M.Γ k)) (a b : List G) : ∀ k, List (Γ' M G k)
  | .inl k => S k
  | .inr false => a
  | .inr true => b

/-- `M`'s statements, run on the wrapper: the stacks `inl k`, the first state component. -/
def lift : TM2.Stmt M.Γ M.Λ M.σ → Stmt' M G
  | .push k f q => .push (.inl k) (fun v => f v.1) (lift q)
  | .peek k f q => .peek (.inl k) (fun v o => (f v.1 o, v.2)) (lift q)
  | .pop k f q => .pop (.inl k) (fun v o => (f v.1 o, v.2)) (lift q)
  | .load a q => .load (fun v => (a v.1, v.2)) (lift q)
  | .branch p q₁ q₂ => .branch (fun v => p v.1) (lift q₁) (lift q₂)
  | .goto f => .goto fun v => .inl (f v.1)
  | .halt => .halt

variable {G} [Inhabited G] (code : G → List Bool) (bit : Bool → M.Γ M.k₀)

/-- Push bits `i - 1`, ..., `0` of the code of the letter held in the state onto `M`'s input
stack (so bit `0` ends on top), then run `q`. -/
def pushBits : ℕ → Stmt' M G → Stmt' M G
  | 0, q => q
  | i + 1, q =>
    .push (.inl M.k₀) (fun v => bit ((code (v.2.getD default)).getD i false)) (pushBits i q)

/-- Copy loop: move one letter from the input stack to the spare stack (which reverses them);
when the input stack is empty, go to the expand loop. -/
def copyStmt : Stmt' M G :=
  .pop (.inr false) (fun v o => (v.1, o))
    (.branch (fun v => v.2.isSome)
      (.push (.inr true) (fun v => v.2.getD default) (.goto fun _ => .inr false))
      (.goto fun _ => .inr true))

/-- Expand loop: pop a letter from the spare stack and push its code onto `M`'s input stack;
when the spare stack is empty, start `M`. -/
def expandStmt (c : ℕ) : Stmt' M G :=
  .pop (.inr true) (fun v o => (v.1, o))
    (.branch (fun v => v.2.isSome)
      (pushBits M code bit c (.goto fun _ => .inr true))
      (.goto fun _ => .inl M.main))

/-- The wrapper's program. -/
def prog (c : ℕ) : M.Λ ⊕ Bool → Stmt' M G
  | .inl l => lift M G (M.m l)
  | .inr false => copyStmt M
  | .inr true => expandStmt M code bit c

variable [Fintype G]

/-- The wrapper: copy, expand, then run `M`. -/
noncomputable abbrev wrap (c : ℕ) : FinTM2 :=
  letI := M.kFin
  letI := M.ΛFin
  letI := M.σFin
  { K := M.K ⊕ Bool
    k₀ := .inr false
    k₁ := .inl M.k₁
    Γ := Γ' M G
    Λ := M.Λ ⊕ Bool
    main := .inr false
    σ := M.σ × Option G
    initialState := (M.initialState, none)
    Γk₀Fin := inferInstanceAs (Fintype G)
    m := prog M code bit c }

end Machine


/-! ## Stack bookkeeping -/

section Stacks

variable {M : FinTM2} {G : Type}

theorem update_stk'_inl (S : ∀ k, List (M.Γ k)) (a b : List G) (k : M.K) (l : List (M.Γ k)) :
    Function.update (stk' S a b) (.inl k) l = stk' (Function.update S k l) a b := by
  funext j
  rcases j with j | _ | _
  · by_cases h : j = k
    · subst h
      simp only [Function.update_self, stk']
    · rw [Function.update_of_ne (fun e => h (Sum.inl_injective e))]
      exact (Function.update_of_ne h l S).symm
  · rfl
  · rfl

theorem update_stk'_false (S : ∀ k, List (M.Γ k)) (a b a' : List G) :
    Function.update (stk' S a b) (.inr false) a' = stk' S a' b := by
  funext j
  rcases j with j | _ | _ <;> rfl

theorem update_stk'_true (S : ∀ k, List (M.Γ k)) (a b b' : List G) :
    Function.update (stk' S a b) (.inr true) b' = stk' S a b' := by
  funext j
  rcases j with j | _ | _ <;> rfl

end Stacks

/-! ## `M` runs unchanged inside the wrapper -/

section Lift

variable (M : FinTM2) (G : Type)

/-- A configuration of `M`, read as one of the wrapper: the new stacks empty, no letter held. -/
def liftCfg (q : TM2.Cfg M.Γ M.Λ M.σ) : Cfg' M G :=
  ⟨q.l.map .inl, (q.var, none), stk' q.stk [] []⟩

theorem stepAux_lift (q : TM2.Stmt M.Γ M.Λ M.σ) (v : M.σ) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (lift M G q) (v, none) (stk' S [] []) = liftCfg M G (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [lift, TM2.stepAux]
    rw [update_stk'_inl]
    exact ih _ _
  | peek k f q ih =>
    simp only [lift, TM2.stepAux]
    exact ih _ _
  | pop k f q ih =>
    simp only [lift, TM2.stepAux]
    rw [update_stk'_inl]
    exact ih _ _
  | load a q ih =>
    simp only [lift, TM2.stepAux]
    exact ih _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [lift, TM2.stepAux]
    cases p v
    · exact ih₂ _ _
    · exact ih₁ _ _
  | goto f => rfl
  | halt => rfl

variable {G} [Inhabited G] [Fintype G] (code : G → List Bool) (bit : Bool → M.Γ M.k₀)
  (c : ℕ)

theorem step_lift (q : M.Cfg) :
    (wrap M code bit c).step (liftCfg M G q) = (M.step q).map (liftCfg M G) := by
  obtain ⟨_ | l, v, S⟩ := q
  · rfl
  · exact congrArg some (stepAux_lift M G (M.m l) v S)

theorem iterate_lift (n : ℕ) (o : Option M.Cfg) :
    (flip bind (wrap M code bit c).step)^[n] (o.map (liftCfg M G)) =
      ((flip bind M.step)^[n] o).map (liftCfg M G) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    cases o with
    | none => rfl
    | some q => exact step_lift M code bit c q

end Lift

/-! ## The two loops -/

section Loops

variable (M : FinTM2) {G : Type} [Inhabited G] [Fintype G] (code : G → List Bool)
  (bit : Bool → M.Γ M.k₀) (c : ℕ)

/-- The copy loop moves the letters `a` onto the spare stack, reversed, in `a.length + 1`
steps. -/
theorem copy_run (S : ∀ k, List (M.Γ k)) (v : M.σ) (a b : List G) (w : Option G) :
    (flip bind (wrap M code bit c).step)^[a.length + 1]
      (some (⟨some (.inr false), (v, w), stk' S a b⟩ : Cfg' M G)) =
      some (⟨some (.inr true), (v, none), stk' S [] (a.reverse ++ b)⟩ : Cfg' M G) := by
  induction a generalizing b w with
  | nil =>
    change some (TM2.Cfg.mk _ _ (Function.update (stk' S [] b) (.inr false) [])) = _
    rw [update_stk'_false]
    rfl
  | cons g a ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (wrap M code bit c).step
        (some (⟨some (.inr false), (v, w), stk' S (g :: a) b⟩ : Cfg' M G)) =
        some (⟨some (.inr false), (v, some g), stk' S a (g :: b)⟩ : Cfg' M G) := by
      change some (TM2.Cfg.mk _ _ (Function.update (Function.update (stk' S (g :: a) b)
        (.inr false) a) (.inr true) (g :: Function.update (stk' S (g :: a) b)
        (.inr false) a (.inr true)))) = _
      rw [update_stk'_false, update_stk'_true]
      rfl
    rw [h1]
    refine (ih _ _).trans ?_
    simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rfl

theorem range_map_getD {β : Type} (f : Bool → β) (l : List Bool) :
    (List.range l.length).map (fun j => f (l.getD j false)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp only [List.length_map, List.length_range] at h₁
    simp [List.getD_eq_getElem?_getD, h₁]

omit [Fintype G] in
theorem stepAux_pushBits (i : ℕ) (q : Stmt' M G) (v : M.σ) (g : G) (S : ∀ k, List (M.Γ k))
    (b : List G) :
    TM2.stepAux (pushBits M code bit i q) (v, some g) (stk' S [] b) =
      TM2.stepAux q (v, some g) (stk' (Function.update S M.k₀
        ((List.range i).map (fun j => bit ((code g).getD j false)) ++ S M.k₀)) [] b) := by
  induction i generalizing S with
  | zero => simp [pushBits, Function.update_eq_self]
  | succ i ih =>
    simp only [pushBits, TM2.stepAux]
    rw [update_stk'_inl, ih, Function.update_idem, Function.update_self, List.range_succ,
      List.map_append, List.append_assoc]
    rfl

/-- The expand loop pops the spare stack `b` and pushes each letter's code onto `M`'s input
stack, in `b.length + 1` steps; then it jumps to `M`'s start. -/
theorem expand_run (hc : ∀ g, (code g).length = c) (S : ∀ k, List (M.Γ k)) (v : M.σ)
    (b : List G) (w : Option G) (m : ℕ) (hm : b.length = m) :
    (flip bind (wrap M code bit c).step)^[m + 1]
      (some (⟨some (.inr true), (v, w), stk' S [] b⟩ : Cfg' M G)) =
      some (⟨some (.inl M.main), (v, none), stk' (Function.update S M.k₀
        ((b.reverse.flatMap code).map bit ++ S M.k₀)) [] []⟩ : Cfg' M G) := by
  subst hm
  induction b generalizing S w with
  | nil =>
    change some (TM2.Cfg.mk _ _ (Function.update (stk' S [] []) (.inr true) [])) = _
    rw [update_stk'_true]
    simp only [List.reverse_nil, List.flatMap_nil, List.map_nil, List.nil_append,
      Function.update_eq_self]
    rfl
  | cons g b ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have hR : (List.range c).map (fun j => bit ((code g).getD j false)) = (code g).map bit := by
      rw [← hc g]
      exact range_map_getD bit (code g)
    have h1 : flip bind (wrap M code bit c).step
        (some (⟨some (.inr true), (v, w), stk' S [] (g :: b)⟩ : Cfg' M G)) =
        some (⟨some (.inr true), (v, some g),
          stk' (Function.update S M.k₀ ((code g).map bit ++ S M.k₀)) [] b⟩ : Cfg' M G) := by
      change some (TM2.stepAux (pushBits M code bit c (.goto fun _ => .inr true)) (v, some g)
        (Function.update (stk' S [] (g :: b)) (.inr true) b)) = _
      rw [update_stk'_true, stepAux_pushBits, hR]
      rfl
    rw [h1]
    refine (ih _ _).trans ?_
    rw [Function.update_idem, Function.update_self]
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append, List.append_assoc]
    rfl

end Loops

/-! ## Start and end configurations -/

section Glue

variable (M : FinTM2) {G : Type} [Inhabited G] [Fintype G] (code : G → List Bool)
  (bit : Bool → M.Γ M.k₀) (c : ℕ)

theorem initList_wrap (s : List ((wrap M code bit c).Γ (wrap M code bit c).k₀)) (L : List G)
    (hs : s = L) :
    initList (wrap M code bit c) s =
      (⟨some (.inr false), (M.initialState, none), stk' (fun _ => []) L []⟩ : Cfg' M G) := by
  subst hs
  exact congrArg (TM2.Cfg.mk _ _) (funext fun k => by rcases k with k | _ | _ <;> rfl)

omit [Inhabited G] [Fintype G] in
theorem liftCfg_initList (s : List (M.Γ M.k₀)) :
    liftCfg M G (initList M s) = ⟨some (.inl M.main), (M.initialState, none),
      stk' (Function.update (fun _ => []) M.k₀ s) [] []⟩ := by
  have hS : (initList M s).stk = Function.update (fun _ => []) M.k₀ s := by
    funext k
    by_cases h : k = M.k₀
    · subst h
      rw [Function.update_self]
      change dite _ _ _ = s
      rw [dite_eq_left rfl]
      rfl
    · rw [Function.update_of_ne h]
      change dite _ _ _ = []
      rw [dite_eq_right h]
  change TM2.Cfg.mk _ _ (stk' (initList M s).stk [] []) = _
  rw [hS]
  rfl

theorem liftCfg_haltList (s : List (M.Γ M.k₁)) :
    liftCfg M G (haltList M s) = haltList (wrap M code bit c) s := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  rcases k with k | _ | _
  · change (haltList M s).stk k = dite _ _ _
    by_cases h : k = M.k₁
    · subst h
      rw [dite_eq_left rfl]
      change dite _ _ _ = s
      rw [dite_eq_left rfl]
      rfl
    · rw [dite_eq_right (fun e => h (Sum.inl_injective e))]
      change dite _ _ _ = []
      rw [dite_eq_right h]
  · rfl
  · rfl

/-- The two loops, from the wrapper's start on the letters `L`: after `2 * (L.length + 1)` steps
the wrapper is at `M`'s start on the codes of `L`. -/
theorem start_run (hc : ∀ g, (code g).length = c)
    (s : List ((wrap M code bit c).Γ (wrap M code bit c).k₀)) (L : List G) (hs : s = L)
    (inp : List (M.Γ M.k₀)) (hinp : inp = (L.flatMap code).map bit) :
    (flip bind (wrap M code bit c).step)^[L.length + 1 + (L.length + 1)]
      (some (initList (wrap M code bit c) s)) =
      (some (initList M inp)).map (liftCfg M G) := by
  rw [Function.iterate_add_apply, initList_wrap M code bit c s L hs]
  rw [copy_run, List.append_nil]
  refine (expand_run M code bit c hc _ _ L.reverse _ L.length List.length_reverse).trans ?_
  subst hinp
  simp only [List.reverse_reverse, List.append_nil]
  exact congrArg some (liftCfg_initList M _).symm

end Glue

/-! ## The main result -/

/-- **Input recoding.** If `f` is polynomial-time computable on the input written as fixed-length
binary codes of letters, it is polynomial-time computable on the letters themselves. -/
theorem recode_input {α β G βΓ : Type} [Finite G] [Inhabited G]
    (code : G → List Bool) (c : ℕ) (hc : ∀ g, (code g).length = c)
    {ea : α → List G} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime (fun a => (ea a).flatMap code) eb f) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  have := Fintype.ofFinite G
  refine ⟨{ tm := wrap h.tm code h.inputAlphabet.symm c
            inputAlphabet := Equiv.refl G
            outputAlphabet := h.outputAlphabet
            time := h.time.comp (Polynomial.C c * Polynomial.X) + 2 * Polynomial.X + 2
            outputsFun := fun a => ?_ }⟩
  obtain ⟨⟨n, hn⟩, hle⟩ := h.outputsFun a
  have hlen : ((ea a).flatMap code).length = c * (ea a).length := by
    rw [List.length_flatMap]
    simp [hc, mul_comm]
  refine ⟨⟨n + ((ea a).length + 1 + ((ea a).length + 1)), ?_⟩, ?_⟩
  · rw [Function.iterate_add_apply,
      start_run h.tm code h.inputAlphabet.symm c hc (List.map (Equiv.refl G).invFun (ea a)) (ea a)
        (List.map_id _) _ rfl]
    refine (iterate_lift h.tm code h.inputAlphabet.symm c n _).trans ?_
    refine (congrArg (Option.map (liftCfg h.tm G)) hn).trans ?_
    exact congrArg some (liftCfg_haltList h.tm code h.inputAlphabet.symm c _)
  · have hle' : n ≤ h.time.eval (c * (ea a).length) :=
      hle.trans_eq (congrArg (fun m => h.time.eval m) hlen)
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega

end PNP.TM2Recode
