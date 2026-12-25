import Ratsol.VC.Bitwise

/-!
# Tests of the bitwise simprocs

The masks are the ones `solc` uses for packed storage in the Range example (`uint128 low, high` in
slot 0; `address keeper, bool frozen` in slot 1), as numbers after `land_ofNat` and `lor_ofNat`.
Each test turns the bitwise terms into arithmetic and closes the goal with `vc_omega`.
-/

namespace RatsolTest.VC

open Ratsol.VC

/-! ## `andMask` -/

-- `and(w, sub(shl(128, 1), 1))`: the low field
example (x : Nat) : x &&& 340282366920938463463374607431768211455 = x % 2 ^ 128 := by
  simp only [andMask, Nat.div_one, Nat.mul_one, Nat.reducePow]

-- `and(w, sub(shl(160, 1), 1))`: an address
example (x : Nat) :
    x &&& 1461501637330902918203684832716283019655932542975 = x % 1461501637330902918203684832716283019655932542976 := by
  simp only [andMask, Nat.div_one, Nat.mul_one]

-- `and(w, not(sub(shl(128, 1), 1)))`: the high field, in place
example (x : Nat) :
    x &&& 115792089237316195423570985008687907852929702298719625575994209400481361428480
      = x / 2 ^ 128 % 2 ^ 128 * 2 ^ 128 := by
  simp only [andMask, Nat.reducePow]

-- `and(w, not(shl(160, 255)))`: every bit but the `frozen` byte (a hole)
example (x : Nat) (hx : x < 2 ^ 256) :
    x &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935 - 255 * 2 ^ 160
      = x / 2 ^ 168 * 2 ^ 168 + x % 2 ^ 160 := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, andMask]
  vc_omega

-- a mask that clears bytes 0 to 7 and 9 to 12 and keeps the byte between them: two runs of ones
example (x : Nat) (hx : x < 2 ^ 256) :
    x &&& 2 ^ 256 - 2 ^ 104 + 255 * 2 ^ 64 = x / 2 ^ 104 * 2 ^ 104 + x / 2 ^ 64 % 2 ^ 8 * 2 ^ 64 := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, andMask]
  vc_omega

-- and one with two holes, on the left: three runs
example (x : Nat) (hx : x < 2 ^ 256) :
    (2 ^ 256 - 2 ^ 104 + 255 * 2 ^ 64 + 255) &&& x
      = x / 2 ^ 104 * 2 ^ 104 + x / 2 ^ 64 % 2 ^ 8 * 2 ^ 64 + x % 2 ^ 8 := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd, andMask]
  vc_omega

-- `and(shl(160, b), shl(160, 255))`: the `frozen` byte, in place
example (b : Nat) (hb : b < 256) : (b * 2 ^ 160) &&& (255 * 2 ^ 160) = b * 2 ^ 160 := by
  simp only [Nat.reducePow, Nat.reduceMul, andMask]
  vc_omega

-- `and(shr(160, w), 0xff)`: the `frozen` byte, shifted down
example (w : Nat) : w / 2 ^ 160 &&& 255 = w / 2 ^ 160 % 2 ^ 8 := by
  simp only [andMask, Nat.div_one, Nat.mul_one, Nat.reducePow]

-- `and(add(size, 31), not(31))`: rounding up to a word in memory, also one run
example (n : Nat) (hn : n < 2 ^ 64) :
    (n + 31) &&& 115792089237316195423570985008687907853269984665640564039457584007913129639904 = (n + 31) / 32 * 32 := by
  simp only [andMask]
  vc_omega

-- the mask on the left, as a run and as a hole
example (x : Nat) : 255 &&& x = x % 256 := by
  simp only [andMask, Nat.div_one, Nat.mul_one]

example (x : Nat) (hx : x < 2 ^ 256) :
    115792089237316195423570985008687907853269984665640564039457584007913129639935 - 255 * 2 ^ 160 &&& x
      = x / 2 ^ 168 * 2 ^ 168 + x % 2 ^ 160 := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, andMask]
  vc_omega

-- not a run, nor a hole below `2 ^ 256`, nor runs of whole bytes: left as it is
example (x : Nat) (h : x &&& 5 = 1) : x &&& 5 = 1 := by
  fail_if_success simp only [andMask] at h
  exact h

/-! ## `orSep` -/

-- writing the address in slot 1 keeps the `frozen` byte, and reads back
example (w a : Nat) (ha : a < 2 ^ 160) :
    ((w &&& 115792089237316195423570985007226406215939081747436879206741300988257197096960) ||| a)
      % 2 ^ 160 = a := by
  simp only [Nat.reducePow, andMask, orSep]
  vc_omega

example (w a : Nat) (ha : a < 2 ^ 160) :
    ((w &&& 115792089237316195423570985007226406215939081747436879206741300988257197096960) ||| a)
      / 2 ^ 160 % 2 ^ 8 = w / 2 ^ 160 % 2 ^ 8 := by
  simp only [Nat.reducePow, andMask, orSep]
  vc_omega

-- writing the `frozen` byte keeps the address (`or(and(w, not(shl(160, 255))), shl(160, b))`)
example (w b : Nat) (hb : b < 256) :
    ((w &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935 - 255 * 2 ^ 160)
      ||| (b * 2 ^ 160)) / 2 ^ 160 % 2 ^ 8 = b := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, andMask, orSep]
  vc_omega

example (w b : Nat) (hb : b < 256) :
    ((w &&& 115792089237316195423570985008687907853269984665640564039457584007913129639935 - 255 * 2 ^ 160)
      ||| (b * 2 ^ 160)) % 2 ^ 160 = w % 2 ^ 160 := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, andMask, orSep]
  vc_omega

-- writing `high` keeps `low` (`or(and(w, 2^128 - 1), shl(128, h))`), operands in either order
example (w h : Nat) :
    ((h * 2 ^ 128) ||| (w &&& 340282366920938463463374607431768211455)) / 2 ^ 128 = h := by
  simp only [Nat.reducePow, andMask, orSep, Nat.div_one, Nat.mul_one]
  vc_omega

-- fields written between others: one byte at bit 24, five at bit 32 and one at bit 232 of a word that
-- keeps the rest, in the order in which `solc` puts them together
example (w x y z : Nat) (hw : w < 2 ^ 256) (hx : x < 2 ^ 40) (hy : y < 2 ^ 8) (hz : z < 2 ^ 8) :
    let r := y * 2 ^ 24 |||
      ((w &&& (2 ^ 256 - 1) - (2 ^ 8 - 1) * 2 ^ 232 - (2 ^ 48 - 1) * 2 ^ 24) ||| x * 2 ^ 32) |||
      z * 2 ^ 232
    r / 2 ^ 24 % 2 ^ 8 = y ∧ r / 2 ^ 32 % 2 ^ 40 = x ∧ r / 2 ^ 232 % 2 ^ 8 = z ∧
      r % 2 ^ 24 = w % 2 ^ 24 ∧ r / 2 ^ 72 % 2 ^ 160 = w / 2 ^ 72 % 2 ^ 160 ∧
      r / 2 ^ 240 = w / 2 ^ 240 := by
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, andMask, orSep]
  vc_omega

-- a field with a constant value above an address: its literal is not a power of two
example (a : Nat) (ha : a < 2 ^ 160) :
    let r := a ||| 14615016373309029182036848327162830196559325429760
    r % 2 ^ 160 = a ∧ r / 2 ^ 160 = 10 := by
  simp only [orSep]
  vc_omega

-- two of them, the second above a sum with the first
example (a : Nat) (ha : a < 2 ^ 160) :
    let r := a ||| 14615016373309029182036848327162830196559325429760 |||
      187072209578355573530071658587684226515959365500928000
    r / 2 ^ 160 % 2 ^ 8 = 10 ∧ r / 2 ^ 168 = 500 := by
  simp only [orSep]
  vc_omega

-- the constant's lowest bit is inside the address: left as it is
example (a : Nat) (_ : a < 2 ^ 160) (h : a ||| 3 * 2 ^ 159 = 1) : a ||| 3 * 2 ^ 159 = 1 := by
  fail_if_success simp only [orSep] at h
  exact h

-- bits that may overlap: left as it is
example (x y : Nat) (h : x ||| y = 1) : x ||| y = 1 := by
  fail_if_success simp only [orSep] at h
  exact h

end RatsolTest.VC
