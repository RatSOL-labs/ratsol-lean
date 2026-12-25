import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.CheckedSigned
import Ratsol.Yul.Elab
import Ratsol.Yul.Harness

/-!
# Checked signed operations in a contract compiled by `solc`

`SignedOps.sol` multiplies, divides and takes remainders of `int256` and `int24` numbers. The kernel
checks that the function table of the contract `solc` compiles it to, read from a snapshot of
`irOptimized` (`scripts/check_signed_yul.py` compares it with the compiler), holds the definitions
`Ratsol.Yul.CheckedSigned` is about, so its theorems apply to calls of them.
-/

namespace RatsolTest.SignedOps

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Math Ratsol.Yul Ratsol.Yul.CheckedSigned

def opsYul : String := include_str "SignedOps.yul"
def opsCode : YulContract := yul_runtime% opsYul
theorem opsCode_read : readRuntime opsYul = .ok opsCode := by kernel_rfl

/-! ## The definitions in the function table -/

theorem ops_mulInt256 :
    opsCode.functions.lookup "checked_mul_int256" = some checkedMulInt256Def := by kernel_rfl

theorem ops_divInt256 :
    opsCode.functions.lookup "checked_div_int256" = some checkedDivInt256Def := by kernel_rfl

theorem ops_modInt256 : opsCode.functions.lookup "mod_int256" = some modInt256Def := by kernel_rfl

theorem ops_mulInt24 :
    opsCode.functions.lookup "checked_mul_int24" = some checkedMulInt24Def := by kernel_rfl

theorem ops_divInt24 :
    opsCode.functions.lookup "checked_div_int24" = some checkedDivInt24Def := by kernel_rfl

/-! ## Calls -/

variable (σ : Storage) (caller : AccountAddress) (value : UInt256) (cd : ByteArray)

/-- A call of the function `f` of the contract, on the words `x` and `y`. -/
abbrev callOp (f : String) (x y : Nat) : Except Yul.Exception (Yul.State × List UInt256) :=
  call 50 [.ofNat x, .ofNat y] (some f) .none (txStateWith opsCode σ caller value cd)

/-- `x / y` on `int256`. -/
theorem divInt256 {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    callOp σ caller value cd "checked_div_int256" x y
      = if signedValue 256 y = 0 then .error (.Revert (panicData panicDivision))
        else if signedValue 256 x = -2 ^ 255 ∧ signedValue 256 y = -1 then
          .error (.Revert (panicData panicOverflow))
        else .ok (txStateWith opsCode σ caller value cd,
          [wordOfInt ((signedValue 256 x).tdiv (signedValue 256 y))]) :=
  call_checkedDivInt256 10 hx hy (RBTree.RBMap.find?_insert_of_eq _ (by simp)) ops_divInt256

#assert_proved divInt256

/-- `type(int256).min / -1` reverts with `Panic(0x11)`. -/
theorem divInt256_min_neg_one :
    callOp σ caller value cd "checked_div_int256" (2 ^ 255) (2 ^ 256 - 1)
      = .error (.Revert (panicData panicOverflow)) := by
  rw [divInt256 σ caller value cd (by decide) (by decide)]
  rfl

#assert_proved divInt256_min_neg_one

/-- `x * y` on `int256`. -/
theorem mulInt256 {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    callOp σ caller value cd "checked_mul_int256" x y
      = if -2 ^ 255 ≤ signedValue 256 x * signedValue 256 y ∧
            signedValue 256 x * signedValue 256 y < 2 ^ 255 then
          .ok (txStateWith opsCode σ caller value cd,
            [wordOfInt (signedValue 256 x * signedValue 256 y)])
        else .error (.Revert (panicData panicOverflow)) :=
  call_checkedMulInt256 10 hx hy (RBTree.RBMap.find?_insert_of_eq _ (by simp)) ops_mulInt256

#assert_proved mulInt256

/-- `x % y` on `int256`. -/
theorem modInt256 {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    callOp σ caller value cd "mod_int256" x y
      = if signedValue 256 y = 0 then .error (.Revert (panicData panicDivision))
        else .ok (txStateWith opsCode σ caller value cd,
          [wordOfInt ((signedValue 256 x).tmod (signedValue 256 y))]) :=
  call_modInt256 10 hx hy (RBTree.RBMap.find?_insert_of_eq _ (by simp)) ops_modInt256

#assert_proved modInt256

/-- `x * y` on `int24`. -/
theorem mulInt24 (x y : Nat) :
    callOp σ caller value cd "checked_mul_int24" x y
      = if -2 ^ 23 ≤ int24Of x * int24Of y ∧ int24Of x * int24Of y < 2 ^ 23 then
          .ok (txStateWith opsCode σ caller value cd, [wordOfInt (int24Of x * int24Of y)])
        else .error (.Revert (panicData panicOverflow)) :=
  call_checkedMulInt24 10 x y (RBTree.RBMap.find?_insert_of_eq _ (by simp)) ops_mulInt24

#assert_proved mulInt24

/-- `x / y` on `int24`. -/
theorem divInt24 (x y : Nat) :
    callOp σ caller value cd "checked_div_int24" x y
      = if int24Of y = 0 then .error (.Revert (panicData panicDivision))
        else if int24Of x = -2 ^ 23 ∧ int24Of y = -1 then
          .error (.Revert (panicData panicOverflow))
        else .ok (txStateWith opsCode σ caller value cd,
          [wordOfInt ((int24Of x).tdiv (int24Of y))]) :=
  call_checkedDivInt24 10 x y (RBTree.RBMap.find?_insert_of_eq _ (by simp)) ops_divInt24

#assert_proved divInt24

end RatsolTest.SignedOps
