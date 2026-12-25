import Ratsol.VC.Fields

/-!
# Tests of the simprocs that read packed fields

`readDiv` and `readMod` on sums of fields at their places in a word, and `castDiv` and `castMod`, which
bring a specification's integers to them. Each result is stated as it is, not up to `omega`.
-/

namespace RatsolTest.VC

open Ratsol.VC

/-! ## `readDiv` -/

-- a mask's division and multiplication
example (x : Nat) : x * 18446744073709551616 / 18446744073709551616 = x := by
  simp only [readDiv]

-- the literal on the left, and a larger power than the divisor
example (x : Nat) : 65536 * x / 256 = x * 256 := by
  simp only [readDiv]

-- a field between two others, one of them constant: only the lower one is still divided
example (h l : Nat) : (131072 + h * 256 + l) / 256 = 512 + h + l / 256 := by
  simp only [readDiv]

-- no term is a multiple: left as it is
example (x y : Nat) (h : (x * 128 + y) / 256 = 1) : (x * 128 + y) / 256 = 1 := by
  fail_if_success simp only [readDiv] at h
  exact h

-- nor is a divisor that is not a power of two touched
example (x : Nat) (h : x * 10 / 10 = 1) : x * 10 / 10 = 1 := by
  fail_if_success simp only [readDiv] at h
  exact h

/-! ## `readMod` -/

example (h l : Nat) : (131072 + h * 256 + l) % 256 = l % 256 := by
  simp only [readMod]

example (x : Nat) : x * 65536 % 256 = 0 := by
  simp only [readMod]

-- a term that occurs twice
example (x : Nat) : (x * 256 + x) % 256 = x % 256 := by
  simp only [readMod]

example (x y : Nat) (h : (x * 128 + y) % 256 = 1) : (x * 128 + y) % 256 = 1 := by
  fail_if_success simp only [readMod] at h
  exact h

/-! ## `castDiv` and `castMod` -/

example (x y : Nat) (h : x / 256 % 16 = y) : (x : Int) / 256 % 16 = y := by
  simp only [castDiv, castMod]
  rw [h]

-- only a literal power of two, and only of a cast
example (x : Nat) (z : Int) (h : (x : Int) / 10 = z % 16) : (x : Int) / 10 = z % 16 := by
  fail_if_success simp only [castDiv, castMod] at h
  exact h

/-! ## Together -/

-- one field compared with another of the same word, which `vc_omega` alone does not prove
example (a : Nat) (h : a + 100 < 2 ^ 64) :
    let w : Nat := 340282366920938463463374607431768211456 + (a + 100) * 18446744073709551616 + a
    (w : Int) % 18446744073709551616 < (w : Int) / 18446744073709551616 % 18446744073709551616 := by
  intro w
  subst w
  fail_if_success vc_omega
  simp only [castDiv, castMod, readDiv, readMod]
  vc_omega

end RatsolTest.VC
