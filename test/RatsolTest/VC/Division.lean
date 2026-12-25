import Ratsol.VC.Division
import Ratsol.VC.Omega
import Ratsol.Math.Signed

/-!
# Tests of `truncDiv` and `truncMod`

A dividend made of natural numbers gives Lean's `/` and `%`; any other is told apart by its sign.
-/

namespace RatsolTest.VC

open Ratsol.VC

-- an unsigned expression: no condition
example (x y d : Nat) (P : Int → Prop) (h : P (((x : Int) * (y + 1) / 3 + 2) / d)) :
    P ((((x : Int) * (y + 1)).tdiv 3 + 2).tdiv d) := by
  simp only [truncDiv]; exact h
example (x y d : Nat) (P : Int → Prop) (h : P (((x : Int) * y) % d)) :
    P (((x : Int) * y).tmod d) := by
  simp only [truncMod]; exact h
example (c : Prop) (x y : Nat) (P : Int → Prop) (h : P (Ratsol.Spec.cond c (x : Int) y / 2)) :
    P ((Ratsol.Spec.cond c (x : Int) y).tdiv 2) := by
  simp only [truncDiv]; exact h

-- a difference: by its sign
example (x y : Nat) (P : Int → Prop)
    (h : P (if 0 ≤ (x : Int) - y then ((x : Int) - y) / 2 else -(-((x : Int) - y) / 2))) :
    P (((x : Int) - y).tdiv 2) := by
  simp only [truncDiv]; exact h

-- rounding toward zero, on both sides of zero and for a negative divisor
example (x y : Nat) (h : (x : Int) - y = -7) :
    ((x : Int) - y).tdiv 2 = -3 ∧ ((x : Int) - y).tmod 2 = -1
      ∧ ((x : Int) - y).tdiv (-2) = 3 := by
  simp only [truncDiv, truncMod]; vc_omega
example (x y : Nat) (h : y ≤ x) : ((x : Int) - y).tdiv 2 = ((x - y) / 2 : Nat) := by
  simp only [truncDiv]; vc_omega

-- a remainder by a negative literal
example (x y : Nat) (h : (x : Int) - y = -7) :
    ((x : Int) - y).tmod (-2) = -1 ∧ ((x : Int) - y).tmod (0 - 2) = -1 := by
  simp only [truncMod]; vc_omega
example (x : Nat) : (x : Int).tmod (0 - 2) = (x : Int) % 2 := by
  simp only [truncMod]

-- an `intN` operand
open Ratsol.Math in
example (x : Nat) (hx : x < 2 ^ 128) (h : signedValue 128 x < 0) :
    (signedValue 128 x).tmod 2 ≤ 0 ∧ (signedValue 128 x).tdiv 2 ≤ 0
      ∧ (signedValue 128 x).tdiv 2 * 2 + (signedValue 128 x).tmod 2 = signedValue 128 x := by
  simp only [truncDiv, truncMod]; vc_omega

-- a zero divisor
example (x y : Nat) : ((x : Int) - y).tdiv 0 = 0 ∧ ((x : Int) - y).tmod 0 = (x : Int) - y := by
  simp only [truncDiv, truncMod]; vc_omega

-- a power is not negative when its base is not, so the sign of the dividend is known
example (x y k : Nat) : ((x : Int) * 2 ^ k).tdiv y = (x : Int) * 2 ^ k / y := by simp only [truncDiv]

end RatsolTest.VC
