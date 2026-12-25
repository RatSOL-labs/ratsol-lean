import Ratsol.Abi.PanicLibrary
import Ratsol.Math.Signed
import Ratsol.Yul.Checked

/-!
# Checked signed multiplication, division and modulo

What a call of the Yul functions `solc` 0.8.39 compiles `x * y`, `x / y` and `x % y` to does, for
`int256` operands, from any storage, memory and variables, with fuel at least 40. The
operands and the results are integers in two's complement (`Ratsol.Math.signedValue`):

- `call_checkedMulInt256`: the product, or `Panic(0x11)` when it does not fit;
- `call_checkedDivInt256`: `Panic(0x12)` for a zero divisor, `Panic(0x11)`
  for the smallest value of the type divided by `-1`, the only quotient that does not fit, and
  otherwise the quotient rounded toward zero;
- `call_modInt256`: `Panic(0x12)` for a zero divisor, and otherwise the remainder, which has the sign
  of the dividend.

The theorems are about function definitions, not about names: they apply to a contract whose
function table holds exactly these definitions, which the kernel can check for each compilation
(`kernel_rfl`). `solc` may also write a function's body in place of a call of it, when it is called
once; the theorems do not apply to that code as it is.
-/

namespace Ratsol.Yul.CheckedSigned

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Math Ratsol

/-! ## The code -/

/-- `checked_mul_int256`. -/
def checkedMulInt256Def : FunctionDefinition := <f
  function checked_mul_int256(x, y) -> product
  {
    product := mul(x, y)
    if and(slt(x, 0), eq(y, shl(255, 1)))
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x11)
      revert(0, 0x24)
    }
    if iszero(or(iszero(x), eq(y, sdiv(product, x))))
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x11)
      revert(0, 0x24)
    }
  }>

/-- `checked_div_int256`. -/
def checkedDivInt256Def : FunctionDefinition := <f
  function checked_div_int256(x, y) -> r
  {
    if iszero(y)
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x12)
      revert(0, 0x24)
    }
    if and(eq(x, shl(255, 1)), eq(y, not(0)))
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x11)
      revert(0, 0x24)
    }
    r := sdiv(x, y)
  }>

/-- `mod_int256`. -/
def modInt256Def : FunctionDefinition := <f
  function mod_int256(x, y) -> r
  {
    if iszero(y)
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x12)
      revert(0, 0x24)
    }
    r := smod(x, y)
  }>

/-! ## Calls -/

section Call

variable {shared : SharedState .Yul} {store : VarStore} {co : Option YulContract}
  {acc : Account .Yul} {f : String}

/-- `solc`'s own panic, in the form symbolic execution leaves it in. -/
private theorem panic_revert (ms : MachineState) (code : Nat) :
    (((ms.mstore (.ofNat 0)
      (.ofNat 0x4e487b7100000000000000000000000000000000000000000000000000000000)).mstore (.ofNat 4)
      (.ofNat code)).evmRevert (.ofNat 0) (.ofNat 36)).H_return = panicData code := by
  have h := panic_H_return ms code
  simp only [panicSelector, Nat.reducePow, Nat.reduceMul] at h
  exact h

/-- What a call of `mod_int256(x, y)` does. -/
theorem call_modInt256 (fuel : Nat) {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some modInt256Def) :
    call (fuel + 40) [.ofNat x, .ofNat y] (some f) co (.Ok shared store)
      = if signedValue 256 y = 0 then .error (.Revert (panicData panicDivision))
        else .ok (.Ok shared store,
          [wordOfInt ((signedValue 256 x).tmod (signedValue 256 y))]) := by
  have h0 : signedValue 256 y = 0 ↔ y = 0 := by rw [signedValue_word]; split <;> omega
  have hz := UInt256.isZero_ofNat y
  rw [Nat.mod_eq_of_lt hy] at hz
  rw [if_congr h0 rfl rfl]
  by_cases hy0 : y = 0
  · rw [ite_eq_left hy0] at hz ⊢
    rw [call]
    simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
    simp only [modInt256Def]
    yul_exec [hz, -UInt256.isZero_ofNat]
    exact panic_revert _ _
  · rw [ite_eq_right hy0] at hz ⊢
    rw [← smod_eq hx hy hy0, call]
    simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
    simp only [modInt256Def]
    yul_exec [hz, -UInt256.isZero_ofNat, -UInt256.smod_ofNat]

/-- What a call of `checked_div_int256(x, y)` does. -/
theorem call_checkedDivInt256 (fuel : Nat) {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some checkedDivInt256Def) :
    call (fuel + 40) [.ofNat x, .ofNat y] (some f) co (.Ok shared store)
      = if signedValue 256 y = 0 then .error (.Revert (panicData panicDivision))
        else if signedValue 256 x = -2 ^ 255 ∧ signedValue 256 y = -1 then
          .error (.Revert (panicData panicOverflow))
        else .ok (.Ok shared store,
          [wordOfInt ((signedValue 256 x).tdiv (signedValue 256 y))]) := by
  have h0 : signedValue 256 y = 0 ↔ y = 0 := by rw [signedValue_word]; split <;> omega
  have hmin : signedValue 256 x = -2 ^ 255 ↔ x = 2 ^ 255 := by rw [signedValue_word]; split <;> omega
  have hone : signedValue 256 y = -1 ↔ y = 2 ^ 256 - 1 := by rw [signedValue_word]; split <;> omega
  have hz := UInt256.isZero_ofNat y
  have he1 := UInt256.eq_ofNat x (2 ^ 255)
  have he2 := UInt256.eq_ofNat y (2 ^ 256 - 1)
  rw [Nat.mod_eq_of_lt hy] at hz he2
  rw [Nat.mod_eq_of_lt hx] at he1
  rw [Nat.mod_eq_of_lt (by decide)] at he1 he2
  rw [if_congr h0 rfl rfl, if_congr (and_congr hmin hone) rfl rfl, ← sdiv_eq hx hy]
  simp only [Nat.reducePow, Nat.reduceSub] at he1 he2 ⊢
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
  simp only [checkedDivInt256Def]
  by_cases hy0 : y = 0
  · rw [ite_eq_left hy0] at hz ⊢
    yul_exec [hz, -UInt256.isZero_ofNat]
    exact panic_revert _ _
  rw [ite_eq_right hy0] at hz ⊢
  split at he1 <;> split at he2 <;> rename_i h1 h2
  · rw [ite_eq_left ⟨h1, h2⟩]
    yul_exec [hz, he1, he2, -UInt256.isZero_ofNat, -UInt256.eq_ofNat]
    exact panic_revert _ _
  all_goals
    rw [ite_eq_right (by simp only [h1, h2, and_false, false_and, not_false_eq_true])]
    yul_exec [hz, he1, he2, -UInt256.isZero_ofNat, -UInt256.eq_ofNat, -UInt256.sdiv_ofNat]

/-- What a call of `checked_mul_int256(x, y)` does. -/
theorem call_checkedMulInt256 (fuel : Nat) {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some checkedMulInt256Def) :
    call (fuel + 40) [.ofNat x, .ofNat y] (some f) co (.Ok shared store)
      = if -2 ^ 255 ≤ signedValue 256 x * signedValue 256 y ∧
            signedValue 256 x * signedValue 256 y < 2 ^ 255 then
          .ok (.Ok shared store, [wordOfInt (signedValue 256 x * signedValue 256 y)])
        else .error (.Revert (panicData panicOverflow)) := by
  rw [if_congr (mul_fits_iff hx hy).symm rfl rfl, ← mul_eq]
  have hz := UInt256.isZero_ofNat x
  have hs := UInt256.slt_ofNat x 0
  have he1 := UInt256.eq_ofNat y (2 ^ 255)
  rw [Nat.mod_eq_of_lt hx] at hz hs
  rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (by decide)] at he1
  have hs' : (UInt256.ofNat x).slt (.ofNat 0) = if 2 ^ 255 ≤ x then .ofNat 1 else .ofNat 0 := by
    rw [hs]
    refine if_congr ?_ rfl rfl
    by_cases h : 2 ^ 255 ≤ x <;> simp
  have he2 := eq_eq_ite (.ofNat y) (((UInt256.ofNat x).mul (.ofNat y)).sdiv (.ofNat x))
  clear hs
  simp only [Nat.reducePow] at hs' he1 ⊢
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
  simp only [checkedMulInt256Def]
  have hi0 : (UInt256.ofNat 0).isZero = .ofNat 1 := by simp
  have hi1 : (UInt256.ofNat 1).isZero = .ofNat 0 := by simp
  split at hs' <;> split at he1 <;> rename_i h1 h2
  · rw [ite_eq_right (fun h => h.1 ⟨h1, h2⟩)]
    yul_exec [hs', he1, -UInt256.slt_ofNat, -UInt256.eq_ofNat]
    exact panic_revert _ _
  all_goals
    split at hz <;> split at he2 <;> rename_i h3 h4 <;>
    first
    | rw [ite_eq_left ⟨by simp only [h1, h2, and_false, false_and, not_false_eq_true], by
        first | exact .inl h3 | exact .inr h4⟩]
      yul_exec [hs', he1, hz, he2, hi0, hi1, -UInt256.slt_ofNat, -UInt256.eq_ofNat, -UInt256.isZero_ofNat,
        -UInt256.mul_ofNat, -UInt256.sdiv_ofNat]
    | rw [ite_eq_right (fun h => h.2.elim h3 h4)]
      yul_exec [hs', he1, hz, he2, hi0, hi1, -UInt256.slt_ofNat, -UInt256.eq_ofNat, -UInt256.isZero_ofNat,
        -UInt256.mul_ofNat, -UInt256.sdiv_ofNat]
      exact panic_revert _ _

end Call

end Ratsol.Yul.CheckedSigned
