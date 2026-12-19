/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.MCSP.FormulaLowerBound

/-!
# Free positions and accepted tables

We adapt the essential-position count from cslib-frontier's `MCSP/FormulaLowerBound.lean`
and the restriction loss from its `MCSP/Restrictions.lean` (copyright 2026 Uladzislau
Artsemyeu, Apache-2.0). We use only the number of tables a function accepts and one accepted
completion of the restriction.
-/

namespace PNP.DieThenShrink

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MCSP Cslib.BitString
open scoped BigOperators

private theorem essential_le {n : ℕ} (f : BooleanFunction n) (free : Finset (Fin n)) :
    (Restrictions.essentialPositions f free).card ≤ formulaSize f := by
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  let ess := Restrictions.essentialPositions f free
  have hpos (i : Fin n) (hi : i ∈ ess) : 1 ≤ F.leafSizeIn {i} := by
    obtain ⟨x, y, hxy, hne⟩ := (Restrictions.mem_essentialPositions.mp hi).2
    by_contra! h
    have hzero : F.leafSizeIn {i} = 0 := by omega
    apply hne
    rw [← hF x, ← hF y]
    exact (F.dependsOn_eval_of_leafSizeIn_eq_zero hzero interpretation)
      fun j hj => hxy j (by simpa using hj)
  calc ess.card = ∑ _i ∈ ess, (1 : ℕ) := by simp
       _ ≤ ∑ i ∈ ess, F.leafSizeIn {i} := Finset.sum_le_sum hpos
       _ = F.leafSizeIn ess := Formula.sum_leafSizeIn_singleton ess F
       _ ≤ F.leafSize := Formula.leafSizeIn_le_leafSize _ _
       _ = _ := hsize

/-- Starting at an accepted table, we can vary every inessential free bit independently.
The bound on the number of accepted tables leaves room for at most `D` such bits. -/
public theorem free_le_essential_add {m D : ℕ} {g : BooleanFunction (2 ^ m)}
    (h₂ : (Restrictions.acceptingTables g).card ≤ 2 ^ D)
    (ρ : PartialAssignment (Fin (2 ^ m)))
    (center : BitString (2 ^ m))
    (hc : ρ.Agrees center) (ha : g center = true) :
    ρ.free.card ≤
      (Restrictions.essentialPositions (g ∘ ρ.fill) ρ.free).card + D := by
  classical
  have fill (x : BitString (2 ^ m)) : ρ.free.piecewise x center = ρ.fill x := by
    funext i
    cases h : ρ i with
    | none => simp [PartialAssignment.mem_free, h]
    | some b => simp [PartialAssignment.mem_free, h, hc i b h]
  have hPow := (Restrictions.pow_card_inessential_le g center ρ.free ha).trans h₂
  simp_rw [fill] at hPow
  have hLost := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hPow
  have hSubset : Restrictions.essentialPositions (fun x => g (ρ.fill x)) ρ.free ⊆ ρ.free :=
    fun i hi => (Restrictions.mem_essentialPositions.mp hi).1
  have hParts := Finset.card_sdiff_add_card_eq_card hSubset
  change ρ.free.card ≤
    (Restrictions.essentialPositions (fun x => g (ρ.fill x)) ρ.free).card + D
  omega

/-- If the zero completion is accepted, all but at most `D` free positions must occur
in every formula for the restricted function. -/
public theorem free_le_formulaSize_add {m D : ℕ} {g : BooleanFunction (2 ^ m)}
    (h₂ : (Restrictions.acceptingTables g).card ≤ 2 ^ D)
    (ρ : PartialAssignment (Fin (2 ^ m)))
    (h₁ : g (ρ.fill (fun _ => false)) = true) :
    ρ.free.card ≤ formulaSize (g ∘ ρ.fill) + D :=
  (free_le_essential_add h₂ ρ _ (PartialAssignment.agrees_fill _ _) h₁).trans
    (Nat.add_le_add_right (essential_le _ _) _)

/-- Each essential free position affects some member of a family that determines `g`.
Summing the restricted formula sizes counts each such position at least once. -/
public theorem free_le_sum_formulaSize_add {m D : ℕ} {g : BooleanFunction (2 ^ m)}
    (h₂ : (Restrictions.acceptingTables g).card ≤ 2 ^ D)
    {ι : Type} [Fintype ι] (F : ι → Formula signature (2 ^ m))
    (determines : ∀ x y,
      (∀ i, (F i).eval interpretation x = (F i).eval interpretation y) →
      g x = g y)
    (ρ : PartialAssignment (Fin (2 ^ m)))
    (center : BitString (2 ^ m))
    (hc : ρ.Agrees center) (ha : g center = true) :
    ρ.free.card ≤
      (∑ i, formulaSize ((F i).eval interpretation ∘ ρ.fill)) + D := by
  let ess := fun f : BooleanFunction (2 ^ m) => Restrictions.essentialPositions f ρ.free
  let piece := fun i => (F i).eval interpretation ∘ ρ.fill
  have loss := free_le_essential_add h₂ ρ center hc ha
  have sub : ess (g ∘ ρ.fill) ⊆ Finset.univ.biUnion (fun i => ess (piece i)) := by
    intro j hj
    obtain ⟨hfree, x, y, hxy, hne⟩ := Restrictions.mem_essentialPositions.mp hj
    by_contra h
    apply hne
    apply determines
    intro i
    by_contra hd
    exact h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Restrictions.mem_essentialPositions.mpr ⟨hfree, x, y, hxy, hd⟩⟩)
  exact loss.trans (Nat.add_le_add_right ((Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => essential_le (piece i) ρ.free))) _)

end PNP.DieThenShrink
