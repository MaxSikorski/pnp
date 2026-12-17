/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.ReuseMass
import PNP.LimitedReuse.GuessCheck
import PNP.ReuseMass.Args
import PNP.ReuseMass.Shrinkage
import PNP.CutWidth.Arithmetic
import PNP.CutWidth.Padding

/-!
# Cut width at the cubic MCSP cutoff

This file gives a lower bound for single-output De Morgan circuits deciding the `N = 2 ^ m`-bit
slice of MCSP at `polynomialRestrictionCutoff 16`, under two caps. Write `S` for the number of
gates and `b` for the number read at least twice (the reused gates). First, the output formula
and each reused gate's formula (below) read at most `k` distinct cut values (`CutWidthLE`).
Second, `k` and `b` together fit the budget `2 ^ k * (b + 1) ≤ 2 ^ (3 t - 5)` at `m = 99 t`.
There is no cap on how many times one reused gate is read.

Cut at the reused gates. This leaves one formula for the output and one for the operation
defining each reused gate. Call the values of the reused gates that a formula reads its cut
values. If a formula reads at most `k` distinct cut values, it has at most `2 ^ k` fixed
versions: copies with its cut values replaced by constants, one for each assignment. Together
the values of all versions determine the output: they fix each reused gate in order, then the
output. So every free bit the restricted MCSP function depends on is one some restricted
version depends on, and the free bits number at most the sum of the restricted versions'
formula sizes plus the MCSP description cost (`fixed_family_shrinkage`). Each version is a fixed
formula that does not depend on the restriction, so shrinkage averages each one separately and
no guessed values are ever conditioned on. This charges a factor `2 ^ k` on circuit size in
place of guess and check's `2 ^ b`.

The width alone is not a sparse-sharing condition. Every cut source is a reused gate, so
`CutWidthLE c b` holds for every circuit, and taking `k = b` gives back guess and check's budget.
Every operation has at most two arguments, so a circuit in which every gate other than the output
gate is read at least twice has width at most `2`. Reads by gates that never reach the output
count too: one dead gate `AND(g, g)` makes `g` reused, the width cap applies to dead reused gates
as well, and for `2 ≤ k` deleting dead gates can break the cap. Padding any circuit of size `S`
with dead readers gives size at most `2 * S`, width at most `2` and `b ≤ S`. The hypothesis that
restricts the circuit is the joint budget, which in particular caps `b`.

The argument counts at most `2 ^ k * (b + 1)` versions with at most `2 ^ k * (2 * S + 1)` input
leaves in all. For `32 < m` and `r ≤ m` restriction rounds, write `D` for
`computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m)`. The argument gives
`N * 2 ^ (-32 r) ≤ 2 ^ k * (19 / 2 ^ 48) ^ r * (2 * S + 1) + 2 ^ k * 8 * (b + 1) + D`.
At `m = 99 t`, `t ≥ 33`, take `r = 3 t`. The left side is `2 ^ (3 t)`. From `t = 33` on,
`D ≤ 2 ^ (3 t - 3)`. Budgeting a quarter each for the versions' additive cost and for `D`, the cap
`2 ^ k * (b + 1) ≤ 2 ^ (3 t - 5)` gives `N ^ 4 ≤ (2 ^ k * S) ^ 3`
(`pow_four_le_of_cutWidth_budget`).
The cap allows `b ≤ m ^ 2` and `2 ^ k ≤ m` together, which gives `N ^ 13 ≤ S ^ 12`
(`pow_thirteen_le_of_cutWidth`). The threshold 33 is where this quarter split first works; the
inequality still gives a contradiction at `t = 32`, but not at `t = 31`.

The argument is ours (2026-12-09). We checked it by hand the same day (no Lean) and found
it valid as a conditional lemma. Later that day we sketched the definitions here (the walk
that stops at reused gates, and a reused gate's formula starting at its arguments). That
sketch was unverified. We wrote these statements on 2026-12-12, including the `m = 99 t`
constants and the joint budget. Those constants and the budget were first checked together
with the statements in this file. Whether this conditional statement is already in
the literature was not checked.

Locality check by hand. The merge-tree oracle circuits behind `PNP.Locality.not_MCSPHardLocal`
are far outside the cap. At `m = 3267` (`t = 33`) the tree has 34 merge levels of 87 bits, and
every state-bit gate two or more levels below the root is read by all `W` gates of its parent
node (`W = stateWidth`, about `2 ^ 176`). So about `2 ^ 3134` gates are reused, and each merge
gate's formula reads at least `2 ^ 87 * W`, about `2 ^ 263`, distinct reused gates, against the
cap `2 ^ k * (b + 1) ≤ 2 ^ 94`. The proof step fails for them too. Take one bottom oracle gate.
Its constant header reads the layer's two constant gates, both reused, so it has four versions,
and it reads `K = 2 ^ 309` table bits. It accepts at most `2 ^ D` settings of those bits: each
accepted setting is the restriction of a table within the cutoff, and
`card_computableFunctions_le_two_pow` counts those tables. It accepts the setting from the zero
completion (every free bit set to `0`) of every restriction used here, because that completion
is a yes table, as in `fixed_family_shrinkage`. With `q` free bits, a formula that ignored `d` of
them would accept at least `2 ^ d` settings, so the version matching the actual constants needs
at least `q - D` ordinary input leaves. After one restriction round their expected number is at
least `K / 2 ^ 32 - D > 2 ^ 276`, while one round of the De Morgan estimate,
`(19 / 2 ^ 48) * leaves + 8`, stays below `2 ^ 266` even if all `K` table bits are charged as
leaves. The shrinkage step therefore fails for a unit-cost oracle gate.

NOT proved: the displayed inequality as a Lean statement (it is prose), the `m ^ 2` target (the same
`N ^ (13 / 12)` bound for circuits with up to `m ^ 2` reused gates and no limit on how often each is
read) with no cut-width cap, bounds for circuits above the budget `2 ^ k * (b + 1) ≤ 2 ^ (3 t - 5)`
(about `N ^ (1 / 33)`, e.g. an output formula reading at least `3 t - 5` distinct reused gates),
`MCSPHard`, or anything about whether P equals NP. Because of dead-reader padding (above), the
theorems imply only tiny bounds for every circuit deciding the slice, such as `S ≥ 2 ^ (3 t - 7)`
(about `N ^ (1 / 33)`) or `S > m ^ 2`. That is no superlinear lower bound for unrestricted circuits.
-/

@[expose] public section

namespace PNP.CutWidth

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Filter
open PNP.LimitedReuse

/-- The first reused gates met walking backwards from `w`. An input contributes nothing, a
reused gate contributes itself and stops the walk, and any other gate takes the union over its
argument slots. Each step goes to earlier gates, so `c.size` steps suffice. -/
def cutSources {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (w : Wire n c.size) :
    Finset (Fin c.size) :=
  let R := reusedGates c
  let step (prev : Wire n c.size → Finset (Fin c.size)) : Wire n c.size → Finset (Fin c.size)
    | .input _ => ∅
    | .gate g =>
      if g ∈ R then {g}
      else Finset.univ.biUnion fun a => prev ((c.program.lines g).wires a)
  step^[c.size] (fun _ => ∅) w

/-- The output and the defining formula of every reused gate each read at most `k` distinct
reused gates. For a reused gate, count the reused gates reached from its arguments, so the gate
does not count itself. Two argument slots reading the same earlier gate count once. Reused gates
the output never reaches still count, both in `b` and in the width cap. -/
def CutWidthLE {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (k : ℕ) : Prop :=
  (cutSources c (c.outputs 0)).card ≤ k ∧
    ∀ g ∈ reusedGates c,
      (Finset.univ.biUnion fun a => cutSources c ((c.program.lines g).wires a)).card ≤ k

/-- Decide the width cap by checking the output and the finite set of reused gates. -/
instance {σ : Signature} {n : ℕ} (c : Circuit σ n 1) (k : ℕ) : Decidable (CutWidthLE c k) :=
  inferInstanceAs (Decidable (_ ∧ _))

section Sources

variable {n : ℕ} (c : Circuit signature n 1)

private def step (prev : Wire n c.size → Finset (Fin c.size)) :
    Wire n c.size → Finset (Fin c.size)
  | .input _ => ∅
  | .gate g =>
    if g ∈ reusedGates c then {g}
    else Finset.univ.biUnion fun a => prev ((c.program.lines g).wires a)

private theorem rank_argument (g : Fin c.size) (a : Fin (signature.Arity (c.program.lines g).op)) :
    GuessCheck.rank ((c.program.lines g).wires a) ≤ g.val := by
  cases h : (c.program.lines g).wires a with
  | input i => exact Nat.zero_le _
  | gate j => exact c.program.lt_of_lines_wires_eq_gate g a j h

-- A wire of rank d has settled after d steps. Each argument has strictly smaller rank.
private theorem settled (w : Wire n c.size) (d : ℕ) (hd : GuessCheck.rank w ≤ d) :
    (step c)^[d] (fun _ => ∅) w = (step c)^[d + 1] (fun _ => ∅) w := by
  induction w using c.program.wire_induction generalizing d with
  | input i =>
    cases d with
    | zero => rfl
    | succ d => simp only [Function.iterate_succ', Function.comp_apply, step]
  | gate g ih =>
    change g.val + 1 ≤ d at hd
    cases d with
    | zero => omega
    | succ d =>
      conv_lhs => rw [Function.iterate_succ']
      conv_rhs => rw [Function.iterate_succ']
      simp only [Function.comp_apply, step]
      split
      · rfl
      apply Finset.biUnion_congr rfl
      intro a _
      exact ih a d ((rank_argument c g a).trans (Nat.le_of_succ_le_succ hd))

private theorem sources_step (w : Wire n c.size) :
    cutSources c w = step c (cutSources c) w := by
  have hs : cutSources c = (step c)^[c.size] (fun _ => ∅) := by
    funext u
    unfold cutSources
    dsimp only
    apply congrArg (fun f : _ → Wire n c.size → Finset (Fin c.size) => f^[c.size] (fun _ => ∅) u)
    funext prev v
    cases v <;> rfl
  rw [hs]
  have h := settled c w c.size (by cases w with
    | input _ => exact Nat.zero_le _
    | gate g => exact g.isLt)
  rw [Function.iterate_succ'] at h
  exact h

private theorem cutSources_input (i : Fin n) : cutSources c (.input i) = ∅ :=
  sources_step c _

private theorem cutSources_gate (g : Fin c.size) :
    cutSources c (.gate g) = if g ∈ reusedGates c then {g}
      else Finset.univ.biUnion fun a => cutSources c ((c.program.lines g).wires a) :=
  sources_step c _

private theorem source_spec (w : Wire n c.size) :
    ∀ j ∈ cutSources c w, j ∈ reusedGates c ∧ j.val < GuessCheck.rank w := by
  induction w using c.program.wire_induction with
  | input i => simp [cutSources_input]
  | gate g ih =>
    rw [cutSources_gate]
    split
    · next hg =>
      intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      exact ⟨hg, Nat.lt_succ_self _⟩
    · intro j hj
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
      obtain ⟨hr, hl⟩ := ih a j ha
      exact ⟨hr, (hl.trans_le (rank_argument c g a)).trans (Nat.lt_succ_self _)⟩

end Sources

section Cofactors

open GuessCheck

variable {n : ℕ} (c : Circuit signature n 1)

-- The assignment matters only where the walk stops.
private theorem cut_congr (τ ν : reusedGates c → Bool) (w : Wire n c.size)
    (h : ∀ g : reusedGates c, g.val ∈ cutSources c w → τ g = ν g) :
    cut c (reusedGates c) τ w = cut c (reusedGates c) ν w := by
  induction w using c.program.wire_induction with
  | input i => simp only [cut.eq_1]
  | gate g ih =>
    rw [cutSources_gate] at h
    by_cases hg : g ∈ reusedGates c
    · rw [ite_eq_left hg] at h
      simp only [cut_gate, hg, ↓reduceDIte, h ⟨g, hg⟩ (Finset.mem_singleton_self _)]
    · rw [ite_eq_right hg] at h
      simp only [cut_gate, hg, ↓reduceDIte, expand]
      congr 1
      funext a
      exact ih a fun j hj => h j (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩)

-- None stands for the output. At a reused gate start with its arguments, bypassing the cut.
private abbrev Part := Option (reusedGates c)

private def sources : Part c → Finset (Fin c.size)
  | none => cutSources c (c.outputs 0)
  | some g => Finset.univ.biUnion fun a => cutSources c ((c.program.lines g.val).wires a)

private def piece (τ : reusedGates c → Bool) : Part c → Formula signature n
  | none => cut c (reusedGates c) τ (c.outputs 0)
  | some g => expand c (reusedGates c) τ g.val

private theorem piece_congr (τ ν : reusedGates c → Bool) (i : Part c)
    (h : ∀ g : reusedGates c, g.val ∈ sources c i → τ g = ν g) :
    piece c τ i = piece c ν i := by
  cases i with
  | none => exact cut_congr c τ ν _ h
  | some g =>
    apply congrArg (Formula.gate _)
    funext a
    exact cut_congr c τ ν _ fun j hj => h j (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩)

private abbrev Index := Σ i : Part c, sources c i → Bool

private def cofactor (p : Index c) : Formula signature n :=
  piece c (fun g => if h : g.val ∈ sources c p.1 then p.2 ⟨g.val, h⟩ else false) p.1

-- Restrict any global guess to a piece, then extend by false outside its sources.
private theorem piece_eq_cofactor (τ : reusedGates c → Bool) (i : Part c) :
    ∃ p, piece c τ i = cofactor c p := by
  have sub : sources c i ⊆ reusedGates c := by
    cases i with
    | none => exact fun j hj => (source_spec c _ j hj).1
    | some g =>
      intro j hj
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hj
      exact (source_spec c _ j ha).1
  refine ⟨⟨i, fun j => τ ⟨j.val, sub j.property⟩⟩, piece_congr c _ _ i ?_⟩
  intro g hg
  simp only [hg, ↓reduceDIte]

private theorem card_assignments {k : ℕ} (hw : CutWidthLE c k) (i : Part c) :
    Fintype.card (sources c i → Bool) ≤ 2 ^ k := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  apply Nat.pow_le_pow_right (by decide)
  cases i with
  | none => exact hw.1
  | some g => exact hw.2 g.val g.property

private theorem cofactor_count {k : ℕ} (hw : CutWidthLE c k) :
    Fintype.card (Index c) ≤ 2 ^ k * ((reusedGates c).card + 1) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Part c, 2 ^ k := Finset.sum_le_sum fun i _ => card_assignments c hw i
    _ = _ := by simp [Part, Nat.mul_comm]

private theorem piece_leaves (τ ν : reusedGates c → Bool) (i : Part c) :
    (piece c τ i).leafSize = (piece c ν i).leafSize := by
  cases i with
  | none => exact PNP.ReuseMass.cut_leaves c (reusedGates c) τ ν _
  | some g => exact Finset.sum_congr rfl fun a _ => PNP.ReuseMass.cut_leaves c (reusedGates c) τ ν _

-- With one assignment per piece the leaf count is exactly that of a guess-and-check branch.
private theorem cofactor_leaves {k : ℕ} (hw : CutWidthLE c k) :
    (∑ p, (cofactor c p).leafSize) ≤ 2 ^ k * (2 * c.size + 1) := by
  let τ : reusedGates c → Bool := fun _ => false
  have hbranch := branch_leaves c (reusedGates c) τ (fun g hg => by
    have h : readCount c (.gate g) < 2 := by simpa [reusedGates] using hg
    rw [PNP.ReuseMass.reader_count]
    exact Nat.le_of_lt_succ h)
  simp only [branch, Formula.leafSize_and, Formula.leafSize_andList, List.map_map,
    Finset.sum_map_toList, Function.comp_apply, checkGate_leaves] at hbranch
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ i : Part c, Fintype.card (sources c i → Bool) * (piece c τ i).leafSize := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ _ : sources c i → Bool, (piece c τ i).leafSize :=
          Finset.sum_congr rfl fun _ _ => piece_leaves c _ τ i
        _ = _ := by simp
    _ ≤ ∑ i : Part c, 2 ^ k * (piece c τ i).leafSize :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (card_assignments c hw i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Fintype.sum_option, Nat.add_comm]
      exact Nat.mul_le_mul_left _ hbranch

-- Take the actual cut values on x. Agreement of all versions means those same guesses
-- pass the checks on y, so the two outputs agree.
private theorem cofactors_determine {f : BooleanFunction n}
    (hc : c.Computes interpretation (single f)) (x y : BitString n)
    (h : ∀ p, (cofactor c p).eval interpretation x = (cofactor c p).eval interpretation y) :
    f x = f y := by
  let R := reusedGates c
  let τ : R → Bool := fun g => c.program.trace interpretation x (.gate g.val)
  have agree (i : Part c) :
      (piece c τ i).eval interpretation x = (piece c τ i).eval interpretation y := by
    obtain ⟨p, hp⟩ := piece_eq_cofactor c τ i
    rw [hp]
    exact h p
  have checks (g : R) : (expand c R τ g.val).eval interpretation y = τ g := by
    refine (agree (some g)).symm.trans ?_
    change _ = c.program.trace interpretation x (.gate g.val)
    rw [c.program.trace_gate]
    exact congrArg (interpretation _) (funext fun _ => cut_eval_trueGuess c R x _)
  calc
    f x = c.program.trace interpretation x (c.outputs 0) := (congrFun (hc x) 0).symm
    _ = (cut c R τ (c.outputs 0)).eval interpretation x := (cut_eval_trueGuess c R x _).symm
    _ = (cut c R τ (c.outputs 0)).eval interpretation y := agree none
    _ = c.program.trace interpretation y (c.outputs 0) := cut_eval_of_checks c R τ y checks _
    _ = f y := congrFun (hc y) 0

end Cofactors

/-- **Cut width.** For `t ≥ 33`, every De Morgan circuit deciding the `2 ^ (99 t)`-bit MCSP
slice at the cubic cutoff whose output formula and reused-gate formulas each read at most `k`
distinct cut values (`CutWidthLE`), and whose reused gates number `b` with
`2 ^ k * (b + 1) ≤ 2 ^ (3 t - 5)`, has `S` gates with `(2 ^ (99 t)) ^ 4 ≤ (2 ^ k * S) ^ 3`, that
is `S ≥ N ^ (4 / 3) / 2 ^ k`. -/
theorem pow_four_le_of_cutWidth_budget (t k : ℕ) (ht : 33 ≤ t)
    (c : Circuit signature (2 ^ (99 * t)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (99 * t))))
    (hw : CutWidthLE c k) (hb : 2 ^ k * ((reusedGates c).card + 1) ≤ 2 ^ (3 * t - 5)) :
    (2 ^ (99 * t) : ℕ) ^ 4 ≤ (2 ^ k * c.size) ^ 3 := by
  have shrink := PNP.ReuseMass.fixed_family_shrinkage (m := 99 * t) (by omega) (3 * t)
    (by omega) (cofactor c) (cofactors_determine c hc)
  calc
    _ = (2 ^ (132 * t) : ℕ) ^ 3 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ _ := by
      apply Nat.pow_le_pow_left
      apply size_of_budget ht hb
      apply shrink.trans
      have count := cofactor_count c hw
      have leaves := cofactor_leaves c hw
      gcongr

/-- At `m ^ 2` reused gates: for `t ≥ 33` and `m = 99 t`, the same circuits with at most `m ^ 2`
reused gates and at most `m` versions per formula (`2 ^ k ≤ m`) have `S` gates with
`(2 ^ m) ^ 4 ≤ (2 ^ k * S) ^ 3`. -/
theorem pow_four_le_of_cutWidth (t k : ℕ) (ht : 33 ≤ t)
    (c : Circuit signature (2 ^ (99 * t)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (99 * t))))
    (hw : CutWidthLE c k) (hb : (reusedGates c).card ≤ (99 * t) ^ 2)
    (hk : 2 ^ k ≤ 99 * t) :
    (2 ^ (99 * t) : ℕ) ^ 4 ≤ (2 ^ k * c.size) ^ 3 := by
  exact pow_four_le_of_cutWidth_budget t k ht c hc hw (square_budget ht hb hk)

/-- Under the same two caps, `(2 ^ m) ^ 13 ≤ S ^ 12`: the `13 / 12` exponent of the earlier rungs,
in terms of circuit size alone. The joint budget alone already gives it, and under these caps the
argument gives `S ≥ N ^ (4 / 3) / m`, well above `13 / 12`. -/
theorem pow_thirteen_le_of_cutWidth (t k : ℕ) (ht : 33 ≤ t)
    (c : Circuit signature (2 ^ (99 * t)) 1)
    (hc : c.Computes interpretation (single (PNP.MoreReuse.M (99 * t))))
    (hw : CutWidthLE c k) (hb : (reusedGates c).card ≤ (99 * t) ^ 2)
    (hk : 2 ^ k ≤ 99 * t) :
    (2 ^ (99 * t) : ℕ) ^ 13 ≤ c.size ^ 12 := by
  have h := pow_four_le_of_cutWidth t k ht c hc hw hb hk
  have hsize : 2 ^ (132 * t) ≤ 2 ^ k * c.size := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    rw [← pow_mul, show 132 * t * 3 = 99 * t * 4 by omega, pow_mul]
    exact h
  have hwidth : 2 ^ k ≤ 2 ^ (3 * t) :=
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (square_budget ht hb hk)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have hs : 2 ^ (129 * t) ≤ c.size := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ (3 * t))
    rw [← pow_add, show 3 * t + 129 * t = 132 * t by omega]
    exact hsize.trans (Nat.mul_le_mul_right _ hwidth)
  calc
    _ ≤ (2 ^ (129 * t) : ℕ) ^ 12 := by
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hs 12

/-- The same bound for infinitely many `m`, simultaneously for all allowed widths. -/
theorem frequently_pow_thirteen_le_of_cutWidth :
    ∃ᶠ m in atTop, ∀ (k : ℕ) (c : Circuit signature (2 ^ m) 1),
      c.Computes interpretation (single (PNP.MoreReuse.M m)) →
        CutWidthLE c k → (reusedGates c).card ≤ m ^ 2 → 2 ^ k ≤ m →
          (2 ^ m : ℕ) ^ 13 ≤ c.size ^ 12 := by
  apply frequently_atTop.2
  intro n
  let t := max 33 n
  have ht : 33 ≤ t := le_max_left _ _
  have hn : n ≤ t := le_max_right _ _
  exact ⟨99 * t, by omega, fun k c => pow_thirteen_le_of_cutWidth t k ht c⟩

/-- **Non-vacuity.** A formula circuit can meet both budgets at every allowed width. It reuses no
gate, so it has width `0` and says nothing about reuse; `exists_circuit_cutWidth_one` is the
witness with `m ^ 2` reused gates at width `1`. -/
theorem exists_circuit_meets_cutWidth (t k : ℕ) (ht : 33 ≤ t) (hk : 2 ^ k ≤ 99 * t) :
    ∃ c : Circuit signature (2 ^ (99 * t)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (99 * t))) ∧ CutWidthLE c k ∧
        (reusedGates c).card ≤ (99 * t) ^ 2 ∧
          2 ^ k * ((reusedGates c).card + 1) ≤ 2 ^ (3 * t - 5) := by
  obtain ⟨F, hF⟩ := Formula.exists_computes (PNP.MoreReuse.M (99 * t))
  have hb : (reusedGates F.toCircuit).card ≤ (99 * t) ^ 2 := by simp [reusedGates_toCircuit]
  refine ⟨F.toCircuit, hF.toCircuit, ⟨?_, ?_⟩, hb, square_budget ht hb hk⟩
  · have sub : cutSources F.toCircuit (F.toCircuit.outputs 0) ⊆ reusedGates F.toCircuit :=
      fun j hj => (source_spec F.toCircuit _ j hj).1
    exact (Finset.card_le_card sub).trans (by simp [reusedGates_toCircuit])
  · simp [reusedGates_toCircuit]

-- Repeated arguments share their sources. Otherwise any two sources are earlier reused
-- gates, which coincide by the wiring condition. Apply this even at a reused gate.
private theorem width_one {n : ℕ} {c : Circuit signature n 1} (hw : OneSourceWiring c) :
    CutWidthLE c 1 := by
  have args (g : Fin c.size)
      (ih : ∀ a, (cutSources c ((c.program.lines g).wires a)).card ≤ 1) :
      (Finset.univ.biUnion fun a => cutSources c ((c.program.lines g).wires a)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hj
    rcases hw g with heq | hearly
    · rw [heq b a] at hb
      exact Finset.card_le_one.mp (ih a) i ha j hb
    · obtain ⟨hir, hil⟩ := source_spec c _ i ha
      obtain ⟨hjr, hjl⟩ := source_spec c _ j hb
      exact hearly i hir (hil.trans_le (rank_argument c g a))
        j hjr (hjl.trans_le (rank_argument c g b))
  have wire (w : Wire n c.size) : (cutSources c w).card ≤ 1 := by
    induction w using c.program.wire_induction with
    | input i => simp [cutSources_input]
    | gate g ih =>
      rw [cutSources_gate]
      split
      · exact (Finset.card_singleton _).le
      · exact args g ih
  exact ⟨wire _, fun g _ => args g fun _ => wire _⟩

/-- **Strictness of the hypotheses.** Write `m = 99 t` and `N = 2 ^ m`. Start with a formula
ending in a double negation `z`. Append `N` ANDs of the current output with `z`, then `m ^ 2 - 1`
ANDs each reading its predecessor twice. After the first chain only `z` is reused, with `N + 1`
reads. Each further AND reads its predecessor twice and so makes it reused, the first of them the
last AND of the first chain, for `m ^ 2` reused gates in all. That is past guess and check's
`3 b ≤ m`, and the reuse mass is at least `N`, past the reuse-mass cap, while every cut formula
reads at most one cut value. This only shows that these hypotheses allow circuits the earlier
ones reject. The same function has a formula circuit with no reused gate, which every earlier
rung already covers, and this witness contains such a formula, so it gives no new lower bound
for the function. -/
theorem exists_circuit_cutWidth_one (t : ℕ) (ht : 33 ≤ t) :
    ∃ c : Circuit signature (2 ^ (99 * t)) 1,
      c.Computes interpretation (single (PNP.MoreReuse.M (99 * t))) ∧
        (reusedGates c).card = (99 * t) ^ 2 ∧ CutWidthLE c 1 ∧
          2 ^ (99 * t) ≤ PNP.ReuseMass.reusedFanOut c := by
  obtain ⟨c, hc, hcount, hw, hreads⟩ :=
    exists_padded_chain (PNP.MoreReuse.M (99 * t)) (2 ^ (99 * t)) ((99 * t) ^ 2 - 1)
      (by positivity)
  have hpos : 0 < (99 * t) ^ 2 := by positivity
  exact ⟨c, hc, hcount.trans (Nat.sub_add_cancel hpos), width_one hw, hreads⟩

end PNP.CutWidth
