import Ratsol
import RatsolTest.Owner.Code
import RatsolTest.Semantics.Jumps

/-!
# The signed arithmetic builtins under `yul_exec`

`sgt`, `signextend`, `sar`, `sdiv` and `smod` on literals, run by the interpreter: `yul_exec` unfolds
each builtin with its step lemma and evaluates it with the literal lemmas of `Ratsol.Yul.Signed`.
Each program stores one result in slot 0. A negative number `-n` is the word `2 ^ 256 - n`.

The last section checks what is left of `signextend` on a symbolic word: arithmetic that `omega`
decides.
-/

namespace RatsolTest.Semantics.Signed

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest.Owner RatsolTest.Semantics Ratsol.Yul

/-- Slot 0 after `prog` runs on any storage, from any caller. -/
abbrev stores (prog : Stmt) (v : Nat) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress),
    slot0 (exec 50 prog .none (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty))
      = some (UInt256.ofNat v)

/-- Runs the program with `yul_exec` and reads slot 0 back. -/
local macro "store_proof" : tactic => `(tactic| (
  intro σ caller
  simp only [slot0, txStateWith]
  yul_exec
  exact Ratsol.Yul.Account.getD_find?_updateStorage _ _ _))

/-- `sgt` reads the words as signed: `0 > -1`. -/
theorem sgtNegative : stores <s { sstore(0, sgt(0, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) } > (1) := by store_proof

#assert_proved sgtNegative

/-- `-1 > -2`. -/
theorem sgtBothNegative : stores <s { sstore(0, sgt(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe)) } > (1) := by store_proof

#assert_proved sgtBothNegative

/-- `-1 > 0` is false, although the word of `-1` is the largest one. -/
theorem sgtNegativeZero : stores <s { sstore(0, sgt(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0)) } > (0) := by store_proof

#assert_proved sgtNegativeZero

/-- `signextend(2, x)` keeps a non-negative `int24`. -/
theorem signextendPositive : stores <s { sstore(0, signextend(2, 0x7fffff)) } > (0x7fffff) := by store_proof

#assert_proved signextendPositive

/-- `signextend(2, x)` fills the upper bytes of a negative `int24` with ones. -/
theorem signextendNegative : stores <s { sstore(0, signextend(2, 0x800000)) } > (2 ^ 256 - 2 ^ 23) := by store_proof

#assert_proved signextendNegative

/-- `signextend(2, x)` ignores the bits above the low three bytes. -/
theorem signextendDropsHighBits : stores <s { sstore(0, signextend(2, 0xab000001)) } > (1) := by store_proof

#assert_proved signextendDropsHighBits

/-- `signextend(31, x)` is `x`. -/
theorem signextendWholeWord : stores <s { sstore(0, signextend(31, 0x8000000000000000000000000000000000000000000000000000000000000000)) } > (2 ^ 255) := by store_proof

#assert_proved signextendWholeWord

/-- `signextend(k, x)` is `x` for `k > 31`. -/
theorem signextendOutOfRange : stores <s { sstore(0, signextend(32, 0xff)) } > (0xff) := by store_proof

#assert_proved signextendOutOfRange

/-- `sar` of a non-negative word is `shr`. -/
theorem sarPositive : stores <s { sstore(0, sar(1, 7)) } > (3) := by store_proof

#assert_proved sarPositive

/-- `sar` rounds toward minus infinity: `-7 >> 1 = -4`. -/
theorem sarNegative : stores <s { sstore(0, sar(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9)) } > (2 ^ 256 - 4) := by store_proof

#assert_proved sarNegative

/-- `sar` of a negative word by 256 or more is `-1`. -/
theorem sarAllBits : stores <s { sstore(0, sar(256, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9)) } > (2 ^ 256 - 1) := by store_proof

#assert_proved sarAllBits

/-- `sdiv` rounds toward zero: `-7 / 2 = -3`. -/
theorem sdivNegative : stores <s { sstore(0, sdiv(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9, 2)) } > (2 ^ 256 - 3) := by store_proof

#assert_proved sdivNegative

/-- `-7 / -2 = 3`. -/
theorem sdivBothNegative : stores <s { sstore(0, sdiv(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe)) } > (3) := by store_proof

#assert_proved sdivBothNegative

/-- `sdiv` by zero is zero. -/
theorem sdivByZero : stores <s { sstore(0, sdiv(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9, 0)) } > (0) := by store_proof

#assert_proved sdivByZero

/-- `-2 ^ 255 / -1` does not fit and wraps to `-2 ^ 255`. -/
theorem sdivOverflow : stores <s { sstore(0, sdiv(0x8000000000000000000000000000000000000000000000000000000000000000, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) } > (2 ^ 255) := by store_proof

#assert_proved sdivOverflow

/-- `smod` takes the sign of the dividend: `-7 % 4 = -3`. -/
theorem smodNegativeDividend : stores <s { sstore(0, smod(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9, 4)) } > (2 ^ 256 - 3) := by store_proof

#assert_proved smodNegativeDividend

/-- `7 % -4 = 3`. -/
theorem smodNegativeDivisor : stores <s { sstore(0, smod(7, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc)) } > (3) := by store_proof

#assert_proved smodNegativeDivisor

/-- `smod` by zero is zero. -/
theorem smodByZero : stores <s { sstore(0, smod(0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9, 0)) } > (0) := by store_proof

#assert_proved smodByZero

-- Controls: a wrong value fails. Rounding toward zero would make `-7 >> 1` equal to `-3`, and an
-- unsigned comparison would make `-1 > 0` true.
example : True := by
  fail_if_success have : stores <s { sstore(0, sar(1, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9)) } > (2 ^ 256 - 3) := by store_proof
  fail_if_success have : stores <s { sstore(0, sgt(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0)) } > 1 := by store_proof
  trivial

/-! ## A symbolic word -/

/-- `solc`'s check that an `int24` argument is clean, `eq(x, signextend(2, x))`: the word is that of a
number from `-2 ^ 23` to `2 ^ 23 - 1`. -/
theorem cleanInt24 (x : Nat) (hx : x < 2 ^ 256) :
    (UInt256.ofNat x).eq ((UInt256.ofNat 2).signextend (UInt256.ofNat x)) = UInt256.ofNat 1
      ↔ x < 2 ^ 23 ∨ 2 ^ 256 - 2 ^ 23 ≤ x := by
  rw [Ratsol.UInt256.signextend_ofNat]
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ite_false,
    Nat.reduceSub]
  split <;> rw [Ratsol.UInt256.eq_ofNat] <;> split <;> simp <;> omega

#assert_proved cleanInt24

end RatsolTest.Semantics.Signed
