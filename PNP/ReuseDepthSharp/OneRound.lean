/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
module

public import CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage
public import CslibFrontier.Probability.KWiseIndependent
import all CslibFrontier.Computability.Circuit.Boolean.Formula.PseudorandomShrinkage.Averaging

/-!
# A sharper estimate for one round

We adapt `expect_formulaSize_comp_hashFill_le` from cslib-frontier's
`Formula/PseudorandomShrinkage/Averaging.lean` (copyright 2026 Uladzislau Artsemyeu,
Apache-2.0). We use its private `BlockTree.expect_restrictedCost_le` through `import all`.
With four times the independence we need at most one block per `P ^ 3` input occurrences,
plus one extra block.
-/

namespace PNP.ReuseDepthSharp

open Cslib Cslib.Circuits.Boolean Cslib.BitString
open scoped BigOperators

/-- With independence at least `4 * P ^ 3`, one round shrinks a formula by `8 / P ^ 3`, with
additive cost `2`: a formula with `L` leaves needs at most `L / P ^ 3 + 1` blocks, and each
block adds `2` to the averaging bound `6 / P ^ 3 * L`. -/
public theorem round_shrink_eight {n : ℕ} {ι Y : Type*} [Fintype ι] [Fintype Y]
    [DecidableEq Y] [Nonempty Y] {h : ι → Fin n → Y} {d : ℕ}
    (hh : Probability.IsKWiseIndependentHash d h) (decode : Y → Option Bool)
    {P q : ℚ≥0} (hP : 1 ≤ P) (hn : P ^ 2 ≤ n) (hdP : 4 * P ^ 3 ≤ d)
    (hp : (𝔼 y, if decode y = none then (1 : ℚ≥0) else 0) = (P ^ 2)⁻¹)
    (hq : ∀ b : Bool, (𝔼 y, if decode y = some b then (1 : ℚ≥0) else 0) = q)
    (f : BooleanFunction n) :
    (𝔼 i, (formulaSize (f ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0)) ≤
      (8 / P ^ 3) * formulaSize f + 2 := by
  have hc : (1 : ℚ≥0) ≤ P ^ 3 := by
    simpa using pow_le_pow_left₀ (by decide : (0 : ℚ≥0) ≤ 1) hP 3
  have hd : 1 ≤ d := by
    have : (1 : ℚ≥0) ≤ d := le_trans (by calc (1:ℚ≥0) ≤ P ^ 3 := hc
        _ ≤ 4 * P ^ 3 := le_mul_of_one_le_left (by positivity) (by norm_num)) hdP
    exact_mod_cast this
  obtain ⟨F, hF, hsize⟩ := exists_computes_leafSize_eq f
  obtain ⟨T, ht, he, hl, hblocks⟩ := BlockTree.exists_blockTree_decomp hd F
  have heval : T.eval = f := funext fun x => (he x).trans (hF x)
  nth_rw 1 [← heval]
  refine (Finset.expect_le_expect fun i _ =>
    (show (formulaSize (T.eval ∘ PartialAssignment.fill (fun j => decode (h i j))) : ℚ≥0) ≤
      T.restrictedCost (fun j => decode (h i j)) by
      exact_mod_cast T.formulaSize_restrict_le_sum ht _)).trans ?_
  rw [T.expect_restrictedCost_comp_hash_eq hh decode ht]
  refine (T.expect_restrictedCost_le decode ((by decide : (0 : ℚ≥0) < 1).trans_le hP)
    hn hp hq).trans ?_
  let L : ℚ≥0 := formulaSize f
  let D : ℚ≥0 := d
  let B : ℚ≥0 := T.numBlocks
  have hD : 0 < D := by dsimp [D]; exact_mod_cast (show 0 < d by omega)
  have hcount : D * B ≤ 4 * L + D := by
    rw [hsize] at hblocks
    dsimp only [D, B, L]
    exact_mod_cast hblocks
  have hP3 : 0 < P ^ 3 := by positivity
  have hbound : B ≤ L / P ^ 3 + 1 := by
    have h1 : B ≤ 4 * L / D + 1 := by
      refine ((le_div_iff₀ hD).mpr (by simpa [mul_comm] using hcount)).trans ?_
      rw [add_div, div_self hD.ne']
    have h2 : 4 * L / D ≤ L / P ^ 3 := by
      calc 4 * L / D ≤ 4 * L / (4 * P ^ 3) := by gcongr
        _ = L / P ^ 3 := by field_simp
    exact h1.trans (by gcongr)
  rw [hl, hsize]
  change 6 / P ^ 3 * L + 2 * B ≤ _
  calc
    _ ≤ 6 / P ^ 3 * L + 2 * (L / P ^ 3 + 1) := by gcongr
    _ = _ := by ring

end PNP.ReuseDepthSharp
