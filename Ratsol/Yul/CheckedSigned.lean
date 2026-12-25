import Ratsol.Abi.PanicLibrary
import Ratsol.Math.Signed
import Ratsol.Yul.Checked

/-!
# Checked signed multiplication, division and modulo

What a call of the Yul functions `solc` 0.8.39 compiles `x * y`, `x / y` and `x % y` to does, for
`int256` and `int24` operands, from any storage, memory and variables, with fuel at least 40. The
operands and the results are integers in two's complement (`Ratsol.Math.signedValue`):

- `call_checkedMulInt256`, `call_checkedMulInt24`: the product, or `Panic(0x11)` when it does not fit
  in the type;
- `call_checkedDivInt256`, `call_checkedDivInt24`: `Panic(0x12)` for a zero divisor, `Panic(0x11)`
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

/-- `checked_mul_int24`. The operands may have any bits above their low three bytes. -/
def checkedMulInt24Def : FunctionDefinition := <f
  function checked_mul_int24(x, y) -> product
  {
    let product_raw := mul(signextend(2, x), signextend(2, y))
    product := signextend(2, product_raw)
    if iszero(eq(product, product_raw))
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x11)
      revert(0, 0x24)
    }
  }>

/-- `checked_div_int24`. -/
def checkedDivInt24Def : FunctionDefinition := <f
  function checked_div_int24(x, y) -> r
  {
    let x_1 := signextend(2, x)
    let y_1 := signextend(2, y)
    if iszero(y_1)
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x12)
      revert(0, 0x24)
    }
    if and(eq(x_1, not(8388607)), eq(y_1, not(0)))
    {
      mstore(0, shl(224, 0x4e487b71))
      mstore(4, 0x11)
      revert(0, 0x24)
    }
    r := sdiv(x_1, y_1)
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

/-- The signed value of the low three bytes of `x`, the `int24` that `solc` reads from a word. -/
abbrev int24Of (x : Nat) : Int := signedValue 24 (x % 2 ^ 24)

theorem int24Of_bounds (x : Nat) : -2 ^ 23 ≤ int24Of x ∧ int24Of x < 2 ^ 23 := by
  unfold int24Of signedValue; split <;> omega

/-- What a call of `checked_mul_int24(x, y)` does. -/
theorem call_checkedMulInt24 (fuel : Nat) (x y : Nat)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some checkedMulInt24Def) :
    call (fuel + 40) [.ofNat x, .ofNat y] (some f) co (.Ok shared store)
      = if -2 ^ 23 ≤ int24Of x * int24Of y ∧ int24Of x * int24Of y < 2 ^ 23 then
          .ok (.Ok shared store, [wordOfInt (int24Of x * int24Of y)])
        else .error (.Revert (panicData panicOverflow)) := by
  have hX := int24Of_bounds x
  have hY := int24Of_bounds y
  have hsx := signextend_eq (k := 2) (by decide) x
  have hsy := signextend_eq (k := 2) (by decide) y
  have hXY : (int24Of x * int24Of y).natAbs ≤ 2 ^ 23 * 2 ^ 23 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hm : (UInt256.ofNat x |> (UInt256.ofNat 2).signextend).mul ((UInt256.ofNat 2).signextend (.ofNat y))
      = wordOfInt (int24Of x * int24Of y) := by
    rw [hsx, hsy]; exact mul_wordOfInt _ _
  generalize int24Of x * int24Of y = p at hXY hm ⊢
  have hp := signextend_eq (k := 2) (by decide) (p % 2 ^ 256).toNat
  change (UInt256.ofNat 2).signextend (wordOfInt p) = wordOfInt (int24Of _) at hp
  have hq := int24Of_bounds (p % 2 ^ 256).toNat
  have hfit : wordOfInt (int24Of (p % 2 ^ 256).toNat) = wordOfInt p ↔ -2 ^ 23 ≤ p ∧ p < 2 ^ 23 := by
    rw [wordOfInt_eq_iff]
    unfold int24Of signedValue at hq ⊢
    split <;> omega
  have he := eq_eq_ite (wordOfInt (int24Of (p % 2 ^ 256).toNat)) (wordOfInt p)
  rw [if_congr hfit rfl rfl] at he
  generalize int24Of (p % 2 ^ 256).toNat = q at hp hfit he
  have hi0 : (UInt256.ofNat 0).isZero = .ofNat 1 := by simp
  have hi1 : (UInt256.ofNat 1).isZero = .ofNat 0 := by simp
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
  simp only [checkedMulInt24Def]
  split at he <;> rename_i h
  · rw [ite_eq_left h, ← hfit.2 h]
    yul_exec [hm, hp, he, hi1, -UInt256.signextend_ofNat, -UInt256.mul_ofNat, -UInt256.isZero_ofNat]
  · rw [ite_eq_right h]
    yul_exec [hm, hp, he, hi0, -UInt256.signextend_ofNat, -UInt256.mul_ofNat, -UInt256.isZero_ofNat]
    exact panic_revert _ _

/-- What a call of `checked_div_int24(x, y)` does. -/
theorem call_checkedDivInt24 (fuel : Nat) (x y : Nat)
    (hacc : shared.accountMap.find? shared.executionEnv.codeOwner = some acc)
    (hf : (co.getD acc.code).functions.lookup f = some checkedDivInt24Def) :
    call (fuel + 40) [.ofNat x, .ofNat y] (some f) co (.Ok shared store)
      = if int24Of y = 0 then .error (.Revert (panicData panicDivision))
        else if int24Of x = -2 ^ 23 ∧ int24Of y = -1 then
          .error (.Revert (panicData panicOverflow))
        else .ok (.Ok shared store, [wordOfInt ((int24Of x).tdiv (int24Of y))]) := by
  have hX := int24Of_bounds x
  have hY := int24Of_bounds y
  have hsx : (UInt256.ofNat 2).signextend (.ofNat x) = wordOfInt (int24Of x) :=
    signextend_eq (k := 2) (by decide) x
  have hsy : (UInt256.ofNat 2).signextend (.ofNat y) = wordOfInt (int24Of y) :=
    signextend_eq (k := 2) (by decide) y
  generalize int24Of x = X at hX hsx ⊢
  generalize int24Of y = Y at hY hsy ⊢
  have hd := sdiv_wordOfInt (i := X) (j := Y) (by omega) (by omega) (by omega) (by omega)
  have hz : (wordOfInt Y).isZero = if Y = 0 then .ofNat 1 else .ofNat 0 := by
    unfold wordOfInt
    rw [UInt256.isZero_ofNat]
    exact if_congr (by omega) rfl rfl
  have he1 := eq_eq_ite (wordOfInt X) (wordOfInt (-2 ^ 23))
  have he2 := eq_eq_ite (wordOfInt Y) (wordOfInt (-1))
  rw [if_congr (wordOfInt_eq_iff.trans (show _ ↔ X = -2 ^ 23 by omega)) rfl rfl] at he1
  rw [if_congr (wordOfInt_eq_iff.trans (show _ ↔ Y = -1 by omega)) rfl rfl] at he2
  have hl1 : wordOfInt (-2 ^ 23) = .ofNat (2 ^ 256 - 2 ^ 23) := by decide
  have hl2 : wordOfInt (-1) = .ofNat (2 ^ 256 - 1) := by decide
  rw [hl1] at he1
  rw [hl2] at he2
  simp only [Nat.reducePow, Nat.reduceSub] at he1 he2
  rw [call]
  simp only [Yul.State.sharedState, Yul.State.executionEnv, hacc, hf]
  simp only [checkedDivInt24Def]
  by_cases hY0 : Y = 0
  · rw [ite_eq_left hY0] at hz ⊢
    yul_exec [hsx, hsy, hz, -UInt256.signextend_ofNat]
    exact panic_revert _ _
  rw [ite_eq_right hY0] at hz ⊢
  split at he1 <;> split at he2 <;> rename_i h1 h2
  · rw [ite_eq_left ⟨h1, h2⟩]
    yul_exec [hsx, hsy, hz, he1, he2, -UInt256.signextend_ofNat]
    exact panic_revert _ _
  all_goals
    rw [ite_eq_right (by simp only [h1, h2, and_false, false_and, not_false_eq_true])]
    yul_exec [hsx, hsy, hz, he1, he2, hd, -UInt256.signextend_ofNat]

end Call

end Ratsol.Yul.CheckedSigned
