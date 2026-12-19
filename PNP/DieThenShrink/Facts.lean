/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import PNP.MoreReuse
public import CslibFrontier.Computability.MCSP.FormulaLowerBound

/-!
# Centres and the cubic MCSP cutoff

We compare the cost of a centre with the cutoff and count the accepted tables. The count
for MCSP adapts cslib-frontier's `MCSP/Restrictions.lean` (copyright 2026 Uladzislau
Artsemyeu, Apache-2.0). For a test that accepts only centres, we can count seeds instead.
-/

namespace PNP.DieThenShrink

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators

/-- The centre, the table with every free position set to zero, has a circuit within the cutoff
whenever its cost bound fits, so the MCSP slice accepts it. -/
public theorem M_accepts_centre_of_cost {m : ℕ} (hm : 32 < m) {d R : ℕ}
    (hfit : 1 + R * (2 * (m + d * (13 * m ^ 2 + 8 * m)) + 4 * 32 + 6) ≤
      polynomialRestrictionCutoff 16 m)
    (ks : Fin R → Fin d → BinaryField m) :
    PNP.MoreReuse.M m
      ((polynomialRestrictions (by omega) ⟨32, hm⟩ (List.ofFn ks)).fill (fun _ => false)) =
        true := by
  apply GapMCSP.slice_yesSet_eq_true_iff.mpr
  apply (complexity_polynomialRestrictions_fill_false_le (by omega) ⟨32, hm⟩
    (List.ofFn ks)).trans
  simpa only [List.length_ofFn] using hfit

/-- We count the tables accepted by the MCSP slice by counting the functions computed
by circuits within the cutoff. -/
public theorem card_acceptingTables_M_le (m : ℕ) :
    (Restrictions.acceptingTables (PNP.MoreReuse.M m)).card ≤
      2 ^ computableFunctionsLogBound m (polynomialRestrictionCutoff 16 m) := by
  let s := polynomialRestrictionCutoff 16
  change (Restrictions.acceptingTables
    ((GapMCSP.yesSet s).slice (2 ^ m))).card ≤
      2 ^ computableFunctionsLogBound m (s m)
  have hAccepted :
      (↑(Restrictions.acceptingTables
        ((GapMCSP.yesSet s).slice (2 ^ m))) : Set (BitString (2 ^ m))) =
      {T | (⟨m, T, s m⟩ : MCSP.Instance) ∈ Cslib.MCSP} := by
    ext T
    simp [MCSP.mem_iff, MCSP.Instance.function]
  rw [← Set.ncard_coe_finset, hAccepted, MCSP.ncard_setOf_mem]
  exact card_computableFunctions_le_two_pow m (s m)

/-- With `2 ^ 48` coefficients, the cutoff covers up to `m` rounds. -/
public theorem cost_le_cutoff_48 {m R : ℕ} (h : R ≤ m) :
    1 + R * (2 * (m + 2 ^ 48 * (13 * m ^ 2 + 8 * m)) + 4 * 32 + 6) ≤
      polynomialRestrictionCutoff 16 m := by
  unfold polynomialRestrictionCutoff
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) 1

/-- Four times as many coefficients cost at most four times as much per round. -/
public theorem cost_le_cutoff_50 {m R : ℕ} (h : 4 * R ≤ m) :
    1 + R * (2 * (m + 2 ^ 50 * (13 * m ^ 2 + 8 * m)) + 4 * 32 + 6) ≤
      polynomialRestrictionCutoff 16 m := by
  unfold polynomialRestrictionCutoff
  apply Nat.add_le_add_left
  generalize 13 * m ^ 2 + 8 * m = X
  calc R * (2 * (m + 2 ^ 50 * X) + 4 * 32 + 6)
      ≤ R * (4 * (2 * (m + 2 ^ (3 * 16) * X) + 8 * 16 + 6)) :=
        Nat.mul_le_mul_left _ (by norm_num; omega)
    _ = (4 * R) * (2 * (m + 2 ^ (3 * 16) * X) + 8 * 16 + 6) := by ring
    _ ≤ m * (2 * (m + 2 ^ (3 * 16) * X) + 8 * 16 + 6) := Nat.mul_le_mul_right _ h

/-- Each seed gives one centre. A function that accepts only centres can accept at most
as many tables as there are seeds. -/
public theorem card_acceptingTables_le_seeds {m : ℕ} (hm : m ≠ 0) {d R : ℕ}
    (ρ : (Fin R → Fin d → BinaryField m) → PartialAssignment (Fin (2 ^ m)))
    (g : BooleanFunction (2 ^ m))
    (hg : ∀ x, g x = true → ∃ ks, x = (ρ ks).fill (fun _ => false)) :
    (Restrictions.acceptingTables g).card ≤ 2 ^ (m * d * R) := by
  calc (Restrictions.acceptingTables g).card
      ≤ (Finset.univ.image (fun ks => (ρ ks).fill (fun _ => false))).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨ks, rfl⟩ := hg x (Restrictions.mem_acceptingTables.mp hx)
        exact Finset.mem_image_of_mem _ (Finset.mem_univ ks)
    _ ≤ Fintype.card (Fin R → Fin d → BinaryField m) := Finset.card_image_le.trans (by simp)
    _ = 2 ^ (m * d * R) := by
        simp only [Fintype.card_fun, Fintype.card_fin, BinaryField.card hm, ← pow_mul]

end PNP.DieThenShrink
