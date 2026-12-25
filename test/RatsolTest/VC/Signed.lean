import Ratsol.VC.Loop

/-!
# `vc_simp` on signed operations

The patterns `solc` compiles signed code to, on symbolic words: the check that an `int24` argument is
clean, a comparison, and the overflow checks of `int24` and `int256` sums and differences. Each
becomes a statement on the signed values, which `vc_loop` closes.
-/

namespace RatsolTest.VC.Signed

open EvmYul Ratsol.Abi Ratsol.Math

/-- An outcome that says whether the condition `c` of an `if` in Yul holds. -/
abbrev branch (c : UInt256) : Except Nat Nat := if c ≠ .ofNat 0 then .error 0 else .ok 1

-- `iszero(eq(x, signextend(2, x)))` does not hold for the word of an `int24`
example (x : Nat) (hx : x < 2 ^ 24) :
    branch ((UInt256.ofNat (signExtend 24 x)).eq
      ((UInt256.ofNat 2).signextend (.ofNat (signExtend 24 x)))).isZero = .ok 1 := by
  vc_loop

-- it holds for a word whose bits above the 24 are not the sign
example (x : Nat) (hx : x < 2 ^ 24) (h : signedValue 24 x < 0) :
    branch ((UInt256.ofNat x).eq ((UInt256.ofNat 2).signextend (.ofNat x))).isZero = .error 0 := by
  vc_loop

-- `slt` on the words of two `int24`
example (x y : Nat) (hx : x < 2 ^ 24) (hy : y < 2 ^ 24) (h : signedValue 24 x < signedValue 24 y) :
    branch ((UInt256.ofNat (signExtend 24 x)).slt (.ofNat (signExtend 24 y))) = .error 0 := by
  vc_loop

/-- `or(sgt(r, 0x7fffff), slt(r, not(0x7fffff)))`: the result `r` is not an `int24`. -/
def outOfInt24 (r : UInt256) : UInt256 :=
  (r.sgt (.ofNat 0x7fffff)).lor (r.slt (UInt256.ofNat 0x7fffff).lnot)

example (x y : Nat) (hx : x < 2 ^ 24) (hy : y < 2 ^ 24)
    (h : signedValue 24 x + signedValue 24 y < -2 ^ 23) :
    branch (outOfInt24 ((UInt256.ofNat (signExtend 24 x)).add (.ofNat (signExtend 24 y))))
      = .error 0 := by
  unfold outOfInt24
  vc_loop

example (x y : Nat) (hx : x < 2 ^ 24) (hy : y < 2 ^ 24) (hl : -2 ^ 23 ≤ signedValue 24 x - signedValue 24 y)
    (hu : signedValue 24 x - signedValue 24 y < 2 ^ 23) :
    branch (outOfInt24 ((UInt256.ofNat (signExtend 24 x)).sub (.ofNat (signExtend 24 y))))
      = .ok 1 := by
  unfold outOfInt24
  vc_loop

/-- The overflow check of `a + b` on `int256`: the sum is less than `b`, and `a` is not negative, or the
    other way round. -/
def addOverflows (a b : UInt256) : UInt256 :=
  ((a.slt (.ofNat 0)).isZero.land ((a.add b).slt b)).lor
    ((a.slt (.ofNat 0)).land ((a.add b).slt b).isZero)

example (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (h : 2 ^ 255 ≤ signedValue 256 x + signedValue 256 y) :
    branch (addOverflows (.ofNat x) (.ofNat y)) = .error 0 := by
  unfold addOverflows
  vc_loop

example (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hl : -2 ^ 255 ≤ signedValue 256 x + signedValue 256 y)
    (hu : signedValue 256 x + signedValue 256 y < 2 ^ 255) :
    branch (addOverflows (.ofNat x) (.ofNat y)) = .ok 1 := by
  unfold addOverflows
  vc_loop

end RatsolTest.VC.Signed
