import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab
import Ratsol.Yul.Harness
import Ratsol.Yul.MulDiv

/-!
# `mulDiv` in contracts compiled by `solc`

Contracts that use OpenZeppelin's `Math.mulDiv` (`*.sol` in this directory), read from
snapshots of `solc`'s `irOptimized` output (`scripts/check_openzeppelin_yul.py` compares them with the
compiler). For two of them, the kernel checks that the contract's function table holds the
definition `Ratsol.Yul.MulDiv` is about, so `call_mulDiv` applies to them:

- `MulDivOnce`: one division, with the check for a zero divisor inlined;
- `MulDivTwice`: several divisions, through `wrapping_div_uint256`.

`MulDivCeil` (the quotient rounded up) and `MulDivShares` (`mulDiv` next to checked arithmetic and
storage) are proved against specifications in `VC.lean`.

In `MulDivConstant` every caller divides by the same constant, and `solc` specializes the function:
its definition is neither of the two, and the theorem does not apply.
-/

namespace RatsolTest.MulDiv

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Abi Ratsol.Yul Ratsol.Yul.MulDiv

def onceYul : String := include_str "MulDivOnce.yul"
def onceCode : YulContract := yul_runtime% onceYul
theorem onceCode_read : readRuntime onceYul = .ok onceCode := by kernel_rfl

def twiceYul : String := include_str "MulDivTwice.yul"
def twiceCode : YulContract := yul_runtime% twiceYul
theorem twiceCode_read : readRuntime twiceYul = .ok twiceCode := by kernel_rfl

def ceilYul : String := include_str "MulDivCeil.yul"
def ceilCode : YulContract := yul_runtime% ceilYul
theorem ceilCode_read : readRuntime ceilYul = .ok ceilCode := by kernel_rfl

def sharesYul : String := include_str "MulDivShares.yul"
def sharesCode : YulContract := yul_runtime% sharesYul
theorem sharesCode_read : readRuntime sharesYul = .ok sharesCode := by kernel_rfl

def constantYul : String := include_str "MulDivConstant.yul"
def constantCode : YulContract := yul_runtime% constantYul
theorem constantCode_read : readRuntime constantYul = .ok constantCode := by kernel_rfl

/-! ## The definitions in the function tables -/

theorem once_mulDiv : onceCode.functions.lookup "fun_mulDiv" = some (mulDivDef divideInline) := by
  kernel_rfl

theorem twice_mulDiv : twiceCode.functions.lookup "fun_mulDiv" =
    some (mulDivDef (divideByCall "wrapping_div_uint256")) := by
  kernel_rfl

theorem twice_wrappingDiv :
    twiceCode.functions.lookup "wrapping_div_uint256" = some wrappingDivDef := by kernel_rfl

/-- Does `code` have `fun_mulDiv` with the definition `f`? Evaluated, to test that it does not. -/
def hasMulDiv (code : YulContract) (f : FunctionDefinition) : Bool :=
  code.functions.lookup "fun_mulDiv" == some f

#guard hasMulDiv onceCode (mulDivDef divideInline)
#guard hasMulDiv twiceCode (mulDivDef (divideByCall "wrapping_div_uint256"))
#guard hasMulDiv ceilCode (mulDivDef divideInline)
#guard hasMulDiv sharesCode (mulDivDef (divideByCall "checked_div_uint256"))
#guard !hasMulDiv onceCode (mulDivDef (divideByCall "wrapping_div_uint256"))
#guard !hasMulDiv constantCode (mulDivDef divideInline)
#guard !hasMulDiv constantCode (mulDivDef (divideByCall "wrapping_div_uint256"))

/-! ## Calls -/

/-- What `fun_mulDiv(x, y, d)` does from the state `s`: `Panic(0x12)` for `d = 0`, `Panic(0x11)` if
the quotient does not fit in a word, and otherwise the quotient. -/
def MulDivSpec (code : YulContract) : Prop :=
  ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (cd : ByteArray) (x y d : Nat),
    x < 2 ^ 256 → y < 2 ^ 256 → d < 2 ^ 256 →
    let s := txStateWith code σ caller value cd
    call 60 [.ofNat x, .ofNat y, .ofNat d] (some "fun_mulDiv") .none s
      = if d = 0 then .error (.Revert (panicData panicDivision))
        else if x * y / d < 2 ^ 256 then .ok (s, [.ofNat (x * y / d)])
        else .error (.Revert (panicData panicOverflow))

theorem once_call : MulDivSpec onceCode := fun _ _ _ _ _ _ _ hx hy hd =>
  call_mulDiv 10 hx hy hd (RBTree.RBMap.find?_insert_of_eq _ (by simp)) once_mulDiv .inline

#assert_proved once_call

theorem twice_call : MulDivSpec twiceCode := fun _ _ _ _ _ _ _ hx hy hd =>
  call_mulDiv 10 hx hy hd (RBTree.RBMap.find?_insert_of_eq _ (by simp)) twice_mulDiv
    (.byCall twice_wrappingDiv)

#assert_proved twice_call

end RatsolTest.MulDiv
