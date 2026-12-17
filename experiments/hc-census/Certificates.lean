/-
Copyright (c) 2026 Max Sikorski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Max Sikorski
-/
import Mathlib

namespace HCCensus

-- Variables follow lexicographic order of the directed edges, with loops omitted.
-- The operators are parameters so the same gate lists can be read over F₂[x].
def circuit2 (mul : α → α → α) (x : Fin 2 → α) : α :=
  mul (x 0) (x 1)

def circuit3 (add mul : α → α → α) (x : Fin 6 → α) : α :=
  let g0 := mul (x 0) (x 3)
  let g1 := mul g0 (x 4)
  let g2 := mul (x 1) (x 2)
  let g3 := mul g2 (x 5)
  add g1 g3

def circuit4 (add mul : α → α → α) (x : Fin 12 → α) : α :=
  let g0 := mul (x 4) (x 8)
  let g1 := mul g0 (x 9)
  let g2 := mul (x 5) (x 6)
  let g3 := mul g2 (x 11)
  let g4 := add g1 g3
  let g5 := mul (x 0) g4
  let g6 := mul (x 5) (x 7)
  let g7 := mul g6 (x 9)
  let g8 := mul (x 3) (x 8)
  let g9 := mul g8 (x 10)
  let g10 := add g7 g9
  let g11 := mul (x 1) g10
  let g12 := mul (x 4) (x 6)
  let g13 := mul g12 (x 10)
  let g14 := mul (x 3) (x 7)
  let g15 := mul g14 (x 11)
  let g16 := add g13 g15
  let g17 := mul (x 2) g16
  let g18 := add g5 g11
  add g18 g17

-- Sum of the products for the cycles written starting at vertex 1.
def hc2 (mul : α → α → α) (x : Fin 2 → α) : α :=
  mul (x 0) (x 1)

def hc3 (add mul : α → α → α) (x : Fin 6 → α) : α :=
  add (mul (mul (x 0) (x 3)) (x 4)) (mul (mul (x 1) (x 2)) (x 5))

def hc4 (add mul : α → α → α) (x : Fin 12 → α) : α :=
  let c0 := mul (mul (mul (x 0) (x 4)) (x 8)) (x 9)
  let c1 := mul (mul (mul (x 0) (x 5)) (x 6)) (x 11)
  let c2 := mul (mul (mul (x 1) (x 5)) (x 7)) (x 9)
  let c3 := mul (mul (mul (x 1) (x 3)) (x 8)) (x 10)
  let c4 := mul (mul (mul (x 2) (x 4)) (x 6)) (x 10)
  let c5 := mul (mul (mul (x 2) (x 3)) (x 7)) (x 11)
  add (add (add (add (add c0 c1) c2) c3) c4) c5

theorem boolean2 : ∀ x : Fin 2 → Bool, circuit2 Bool.and x = hc2 Bool.and x := by
  decide

theorem boolean3 : ∀ x : Fin 6 → Bool, circuit3 Bool.xor Bool.and x = hc3 Bool.xor Bool.and x := by
  decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem boolean4Rows : ∀ (a b c d e f g h i j k l : Bool),
    circuit4 Bool.xor Bool.and ![a, b, c, d, e, f, g, h, i, j, k, l] =
    hc4 Bool.xor Bool.and ![a, b, c, d, e, f, g, h, i, j, k, l] := by
  decide

theorem boolean4 (x : Fin 12 → Bool) : circuit4 Bool.xor Bool.and x = hc4 Bool.xor Bool.and x := by
  have h : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11] = x := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact boolean4Rows _ _ _ _ _ _ _ _ _ _ _ _

theorem formal2 :
    circuit2 (· * ·) (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) (ZMod 2)) =
    hc2 (· * ·) MvPolynomial.X := by
  rfl

theorem formal3 :
    circuit3 (· + ·) (· * ·) (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) (ZMod 2)) =
    hc3 (· + ·) (· * ·) MvPolynomial.X := by
  rfl

theorem formal4 :
    circuit4 (· + ·) (· * ·) (MvPolynomial.X : Fin 12 → MvPolynomial (Fin 12) (ZMod 2)) =
    hc4 (· + ·) (· * ·) MvPolynomial.X := by
  unfold circuit4 hc4
  ring

#print axioms boolean2
#print axioms boolean3
#print axioms boolean4
#print axioms formal2
#print axioms formal3
#print axioms formal4

end HCCensus
