/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.Basic
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite alphabets on every stack (for machines with a finite output alphabet)

Mathlib's `FinTM2` asks for a finite alphabet only on the input stack. The other stacks may have
infinite alphabets (for example, a stack of natural numbers). Cook's machines, and most other
libraries (cslib-frontier among them), use finite alphabets everywhere. This file closes that gap.

The idea: a machine's program is a finite object. It has finitely many labels, each label's
statement is a finite tree, and each `push` writes `f v` for an internal state `v`, of which there
are finitely many. So only finitely many symbols can ever be pushed onto each stack. Restrict
every stack to those symbols (plus the whole input and output alphabets) and the new machine runs
in lock-step with the old one: the same configurations, read through the inclusion, at every step.

Main results:

* `restrictTM_evals`, `restrictTM_outputsInTime`: the restricted machine gives the same output
  after exactly the same number of steps, so within any step bound the original meets.
* `exists_finite_alphabets`: any `TM2ComputableInPolyTime` with a finite output alphabet can be
  replaced by one whose every stack alphabet is finite, with the same time polynomial.
* `InP_iff_finite` and `InNP_iff_finite`: `InP` and `InNP` do not change if we demand finite
  alphabets on every stack.

What this does NOT prove: anything about P vs NP; that our classes equal cslib-frontier's (this is
only the first step of that bridge); or that multi-stack machines and one-tape machines agree up to
polynomial time.
-/

@[expose] public section

namespace PNP.FiniteAlphabet

open Turing Computability

section Stmt

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

/-- Every symbol a statement can push, tagged with the stack it goes on. -/
def pushed : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ pushed q
  | .peek _ _ q => pushed q
  | .pop _ _ q => pushed q
  | .load _ q => pushed q
  | .branch _ q₁ q₂ => pushed q₁ ∪ pushed q₂
  | .goto _ => ∅
  | .halt => ∅

/-- With finitely many internal states, a statement can push only finitely many symbols. -/
theorem pushed_finite [Finite σ] (q : TM2.Stmt Γ Λ σ) : (pushed q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ _ ih => exact ih
  | pop _ _ _ ih => exact ih
  | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

/-- The same statement over smaller alphabets `R k ⊆ Γ k`, given that `R` holds every symbol the
statement pushes. Reads (`peek`, `pop`) see the symbol through the inclusion. -/
def restrict (R : ∀ k, Set (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (∀ k g, (⟨k, g⟩ : Σ k, Γ k) ∈ pushed q → g ∈ R k) →
      TM2.Stmt (fun k => R k) Λ σ
  | .push k f q, h =>
    .push k (fun v => ⟨f v, h k (f v) (Or.inl ⟨v, rfl⟩)⟩)
      (restrict R q fun k g hg => h k g (Or.inr hg))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (restrict R q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (restrict R q h)
  | .load a q, h => .load a (restrict R q h)
  | .branch p q₁ q₂, h =>
    .branch p (restrict R q₁ fun k g hg => h k g (Or.inl hg))
      (restrict R q₂ fun k g hg => h k g (Or.inr hg))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

/-- Read a configuration over the smaller alphabets as one over the original alphabets. -/
def cfgMap (R : ∀ k, Set (Γ k)) (c : TM2.Cfg (fun k => R k) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem cfgMap_injective (R : ∀ k, Set (Γ k)) :
    Function.Injective (cfgMap (Λ := Λ) (σ := σ) R) := by
  rintro ⟨l₁, v₁, S₁⟩ ⟨l₂, v₂, S₂⟩ h
  simp only [cfgMap, TM2.Cfg.mk.injEq] at h
  obtain ⟨rfl, rfl, hS⟩ := h
  congr 1
  funext k
  exact List.map_injective_iff.2 Subtype.val_injective (congrFun hS k)

variable [DecidableEq K]

/-- One statement, run on the smaller alphabets, does exactly what it does on the original ones. -/
theorem stepAux_restrict (R : ∀ k, Set (Γ k)) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ k g, (⟨k, g⟩ : Σ k, Γ k) ∈ pushed q → g ∈ R k) (v : σ) (S : ∀ k, List (R k)) :
    cfgMap R (TM2.stepAux (restrict R q h) v S) =
      TM2.stepAux q v (fun k => (S k).map Subtype.val) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [restrict, TM2.stepAux, ih]
    congr 1
    funext k'
    rw [Function.apply_update (fun k (l : List (R k)) => l.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [restrict, TM2.stepAux, List.head?_map]
    exact ih h _ _
  | pop k f q ih =>
    simp only [restrict, TM2.stepAux, List.head?_map]
    refine (ih h _ _).trans (congrArg _ (funext fun k' => ?_))
    rw [Function.apply_update (fun k (l : List (R k)) => l.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [restrict, TM2.stepAux]
    exact ih h _ _
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [restrict, TM2.stepAux]
    cases p v <;> simp [ih₁, ih₂]
  | goto f => rfl
  | halt => rfl

end Stmt

/-! ## The restricted machine -/

section Machine

variable (tm : FinTM2)

/-- Every symbol any label of `tm` can push. -/
def allPushed : Set (Σ k, tm.Γ k) := ⋃ l, pushed (tm.m l)

/-- The kept symbols on stack `k`: the whole alphabet on the input and output stacks, and on
every stack whatever the program can push. -/
def keep (k : tm.K) : Set (tm.Γ k) :=
  {g | k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, g⟩ : Σ k, tm.Γ k) ∈ allPushed tm}

theorem keep_k₀ (g : tm.Γ tm.k₀) : g ∈ keep tm tm.k₀ := Or.inl rfl

theorem keep_k₁ (g : tm.Γ tm.k₁) : g ∈ keep tm tm.k₁ := Or.inr (Or.inl rfl)

theorem pushed_keep (l : tm.Λ) (k : tm.K) (g : tm.Γ k)
    (hg : (⟨k, g⟩ : Σ k, tm.Γ k) ∈ pushed (tm.m l)) : g ∈ keep tm k :=
  Or.inr (Or.inr (Set.mem_iUnion.2 ⟨l, hg⟩))

/-- `tm` with every stack alphabet cut down to `keep tm k`. Same stacks, labels, states, program
shape and start; only the alphabets shrink. -/
noncomputable abbrev restrictTM : FinTM2 where
  K := tm.K
  kDecidableEq := tm.kDecidableEq
  kFin := tm.kFin
  k₀ := tm.k₀
  k₁ := tm.k₁
  Γ k := keep tm k
  Λ := tm.Λ
  main := tm.main
  ΛFin := tm.ΛFin
  σ := tm.σ
  initialState := tm.initialState
  σFin := tm.σFin
  Γk₀Fin := @Fintype.ofFinite _ (@Subtype.finite _ (@Finite.of_fintype _ tm.Γk₀Fin) _)
  m l := restrict (keep tm) (tm.m l) (pushed_keep tm l)

/-- One step of the restricted machine is one step of `tm`, read through the inclusion. -/
theorem step_restrictTM (c : (restrictTM tm).Cfg) :
    tm.step (cfgMap (keep tm) c) = ((restrictTM tm).step c).map (cfgMap (keep tm)) := by
  obtain ⟨_ | l, v, S⟩ := c
  · rfl
  · exact congrArg some (stepAux_restrict (keep tm) (tm.m l) (pushed_keep tm l) v S).symm

theorem iterate_restrictTM (n : ℕ) (o : Option (restrictTM tm).Cfg) :
    (flip bind tm.step)^[n] (o.map (cfgMap (keep tm))) =
      ((flip bind (restrictTM tm).step)^[n] o).map (cfgMap (keep tm)) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    cases o with
    | none => rfl
    | some c => exact step_restrictTM tm c

theorem cfgMap_initList (s : List ((restrictTM tm).Γ (restrictTM tm).k₀)) :
    cfgMap (keep tm) (initList (restrictTM tm) s) = initList tm (s.map Subtype.val) := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  change List.map Subtype.val (dite _ _ _) = dite _ _ _
  split
  · rename_i h; subst h; rfl
  · rfl

theorem cfgMap_haltList (s : List ((restrictTM tm).Γ (restrictTM tm).k₁)) :
    cfgMap (keep tm) (haltList (restrictTM tm) s) = haltList tm (s.map Subtype.val) := by
  refine congrArg (TM2.Cfg.mk _ _) (funext fun k => ?_)
  change List.map Subtype.val (dite _ _ _) = dite _ _ _
  split
  · rename_i h; subst h; rfl
  · rfl

/-- A run of `tm` from an input over the kept symbols is a run of the restricted machine, with the
same number of steps. -/
theorem restrictTM_evals (s' : List ((restrictTM tm).Γ (restrictTM tm).k₀))
    (out' : List ((restrictTM tm).Γ (restrictTM tm).k₁)) (n : ℕ)
    (hn : (flip bind tm.step)^[n] (some (initList tm (s'.map Subtype.val))) =
      some (haltList tm (out'.map Subtype.val))) :
    (flip bind (restrictTM tm).step)^[n] (some (initList (restrictTM tm) s')) =
      some (haltList (restrictTM tm) out') := by
  apply Option.map_injective (cfgMap_injective (keep tm))
  rw [← iterate_restrictTM]
  change (flip bind tm.step)^[n] (some (cfgMap (keep tm) (initList (restrictTM tm) _))) =
    some (cfgMap (keep tm) (haltList (restrictTM tm) _))
  rw [cfgMap_initList, cfgMap_haltList]
  exact hn

/-- **The restricted machine computes the same output within the same step bound `m`.** It uses
exactly the original run's step count `h.steps` (see `restrictTM_evals`). A `def`, because
Mathlib's `TM2OutputsInTime` carries the step count as data. -/
def restrictTM_outputsInTime {s : List (tm.Γ tm.k₀)} {out : List (tm.Γ tm.k₁)} {m : ℕ}
    (s' : List ((restrictTM tm).Γ (restrictTM tm).k₀))
    (out' : List ((restrictTM tm).Γ (restrictTM tm).k₁))
    (hs : s'.map Subtype.val = s) (ho : out'.map Subtype.val = out)
    (h : TM2OutputsInTime tm s (some out) m) :
    TM2OutputsInTime (restrictTM tm) s' (some out') m :=
  ⟨⟨h.steps, restrictTM_evals tm s' out' h.steps (by rw [hs, ho]; exact h.evals_in_steps)⟩,
    h.steps_le_m⟩

/-- If `tm`'s output alphabet is finite, every stack alphabet of `restrictTM tm` is finite. -/
theorem restrictTM_finite [Finite (tm.Γ tm.k₁)] (k : tm.K) : Finite ((restrictTM tm).Γ k) := by
  have hfin : (keep tm k).Finite := by
    have h₀ : {g : tm.Γ k | k = tm.k₀}.Finite := by
      by_cases hk : k = tm.k₀
      · subst hk
        have : Finite (tm.Γ tm.k₀) := @Finite.of_fintype _ tm.Γk₀Fin
        exact Set.toFinite _
      · simp [hk]
    have h₁ : {g : tm.Γ k | k = tm.k₁}.Finite := by
      by_cases hk : k = tm.k₁
      · subst hk
        exact Set.toFinite _
      · simp [hk]
    have h₂ : {g : tm.Γ k | (⟨k, g⟩ : Σ k, tm.Γ k) ∈ allPushed tm}.Finite := by
      have : Finite tm.Λ := @Finite.of_fintype _ tm.ΛFin
      have : Finite tm.σ := @Finite.of_fintype _ tm.σFin
      have hall : (allPushed tm).Finite := Set.finite_iUnion fun l => pushed_finite (tm.m l)
      exact hall.preimage (sigma_mk_injective.injOn)
    exact (h₀.union (h₁.union h₂)).subset fun g hg => hg
  exact hfin.to_subtype

end Machine

/-! ## Polynomial-time computability with finite alphabets everywhere -/

/-- **Alphabet shrinking.** A polynomial-time machine with a finite output alphabet can be
replaced by one whose every stack alphabet is finite, with the same time polynomial. -/
theorem exists_finite_alphabets {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {f : α → β} (h : TM2ComputableInPolyTime ea eb f) :
    ∃ h' : TM2ComputableInPolyTime ea eb f, (∀ k, Finite (h'.tm.Γ k)) ∧ h'.time = h.time := by
  have : Finite (h.tm.Γ h.tm.k₁) := Finite.of_equiv _ h.outputAlphabet.symm
  refine ⟨{ tm := restrictTM h.tm,
             inputAlphabet := (Equiv.subtypeUnivEquiv (keep_k₀ h.tm)).trans h.inputAlphabet,
             outputAlphabet := (Equiv.subtypeUnivEquiv (keep_k₁ h.tm)).trans h.outputAlphabet,
             time := h.time,
             outputsFun := fun a => restrictTM_outputsInTime h.tm _ _
               (by rw [List.map_map]; rfl) (by rw [List.map_map]; rfl) (h.outputsFun a) },
    restrictTM_finite h.tm, rfl⟩

/-- `InP` does not change if every stack alphabet must be finite. -/
theorem InP_iff_finite (L : Language Bool) :
    InP L ↔ ∃ f : List Bool → Bool,
      (∃ h : TM2ComputableInPolyTime listBoolEnc.encode encodingBoolBool.encode f,
        ∀ k, Finite (h.tm.Γ k)) ∧ ∀ x, x ∈ L ↔ f x = true := by
  constructor
  · rintro ⟨f, ⟨h⟩, hL⟩
    obtain ⟨h', hfin, -⟩ := exists_finite_alphabets h
    exact ⟨f, ⟨h', hfin⟩, hL⟩
  · rintro ⟨f, ⟨h, -⟩, hL⟩
    exact ⟨f, ⟨h⟩, hL⟩

/-- `InNP` does not change if every stack alphabet of the verifier must be finite. -/
theorem InNP_iff_finite (L : Language Bool) :
    InNP L ↔ ∃ (V : List Bool × List Bool → Bool) (q : Polynomial ℕ),
      (∃ h : TM2ComputableInPolyTime pairEnc.encode encodingBoolBool.encode V,
        ∀ k, Finite (h.tm.Γ k)) ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval x.length ∧ V (x, w) = true := by
  constructor
  · rintro ⟨V, q, ⟨h⟩, hL⟩
    obtain ⟨h', hfin, -⟩ := exists_finite_alphabets h
    exact ⟨V, q, ⟨h', hfin⟩, hL⟩
  · rintro ⟨V, q, ⟨h, -⟩, hL⟩
    exact ⟨V, q, ⟨h⟩, hL⟩

end PNP.FiniteAlphabet
