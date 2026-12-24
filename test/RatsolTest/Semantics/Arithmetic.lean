import Ratsol
import RatsolTest.Owner.Code
import RatsolTest.Semantics.Jumps

/-!
# The unsigned arithmetic builtins under `yul_exec`

`mul`, `div`, `mod`, `exp`, `addmod`, `mulmod`, `xor` and `byte` on literals, run by the
interpreter: `yul_exec` unfolds each builtin with its step lemma and evaluates it with the literal
lemmas of `Ratsol.Yul.UInt256`. Each program stores one result in slot 0; the cases include
overflow, division and modulo by zero, and `addmod`/`mulmod` whose sum or product exceeds `2 ^ 256`.
-/

namespace RatsolTest.Semantics

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest.Owner Ratsol.Yul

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

/-- `mul` of small words. -/
theorem mulSmall : stores <s { sstore(0, mul(6, 7)) } > (42) := by store_proof

#assert_proved mulSmall

/-- `mul` wraps modulo `2 ^ 256`: `(2 ^ 255 + 3) * 2`. -/
theorem mulWraps : stores <s { sstore(0, mul(0x8000000000000000000000000000000000000000000000000000000000000003, 2)) } > (6) := by store_proof

#assert_proved mulWraps

/-- `div` rounds down. -/
theorem divRoundsDown : stores <s { sstore(0, div(7, 2)) } > (3) := by store_proof

#assert_proved divRoundsDown

/-- `div` by zero is zero. -/
theorem divByZero : stores <s { sstore(0, div(7, 0)) } > (0) := by store_proof

#assert_proved divByZero

/-- `mod` of small words. -/
theorem modSmall : stores <s { sstore(0, mod(7, 4)) } > (3) := by store_proof

#assert_proved modSmall

/-- `mod` by zero is zero, unlike `Nat`'s `7 % 0 = 7`. -/
theorem modByZero : stores <s { sstore(0, mod(7, 0)) } > (0) := by store_proof

#assert_proved modByZero

/-- `exp` of small words. -/
theorem expSmall : stores <s { sstore(0, exp(10, 18)) } > (10 ^ 18) := by store_proof

#assert_proved expSmall

/-- `exp` wraps modulo `2 ^ 256`. -/
theorem expWraps : stores <s { sstore(0, exp(2, 256)) } > (0) := by store_proof

#assert_proved expWraps

/-- `exp(0, 0)` is one. -/
theorem expZero : stores <s { sstore(0, exp(0, 0)) } > (1) := by store_proof

#assert_proved expZero

/-- `addmod` reduces the full sum, not the sum modulo `2 ^ 256` (which would give `1`). -/
theorem addmodNoWrap : stores <s { sstore(0, addmod(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 2, 7)) } > ((2 ^ 256 + 1) % 7) := by store_proof

#assert_proved addmodNoWrap

/-- `addmod` by zero is zero. -/
theorem addmodByZero : stores <s { sstore(0, addmod(5, 4, 0)) } > (0) := by store_proof

#assert_proved addmodByZero

/-- `mulmod` reduces the full product. -/
theorem mulmodNoWrap : stores <s { sstore(0, mulmod(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 7)) } > ((2 ^ 256 - 1) * (2 ^ 256 - 1) % 7) := by store_proof

#assert_proved mulmodNoWrap

/-- `mulmod` by zero is zero. -/
theorem mulmodByZero : stores <s { sstore(0, mulmod(5, 4, 0)) } > (0) := by store_proof

#assert_proved mulmodByZero

/-- `xor` of `0b1100` and `0b1010`. -/
theorem xorBits : stores <s { sstore(0, xor(12, 10)) } > (6) := by store_proof

#assert_proved xorBits

/-- `byte(31, x)` is the least significant byte. -/
theorem byteLowest : stores <s { sstore(0, byte(31, 0x1234)) } > (0x34) := by store_proof

#assert_proved byteLowest

/-- `byte(30, x)` is the next one. -/
theorem byteNext : stores <s { sstore(0, byte(30, 0x1234)) } > (0x12) := by store_proof

#assert_proved byteNext

/-- `byte(0, x)` is the most significant byte. -/
theorem byteHighest : stores <s { sstore(0, byte(0, 0xab00000000000000000000000000000000000000000000000000000000000000)) } > (0xab) := by store_proof

#assert_proved byteHighest

/-- `byte(i, x)` is zero for `i > 31`. -/
theorem byteOutOfRange : stores <s { sstore(0, byte(32, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) } > (0) := by store_proof

#assert_proved byteOutOfRange

-- Controls: a wrong value fails. The sum reduced modulo `2 ^ 256` first would give `1`, and byte 0
-- of a small word is its most significant byte, `0`.
example : True := by
  fail_if_success have : stores <s { sstore(0, addmod(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 2, 7)) } > 1 := by store_proof
  fail_if_success have : stores <s { sstore(0, byte(0, 0x1234)) } > 0x34 := by store_proof
  trivial

end RatsolTest.Semantics
