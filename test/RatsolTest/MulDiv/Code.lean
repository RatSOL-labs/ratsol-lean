import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Elab
import Ratsol.Yul.Harness
import Ratsol.Yul.MulDivConstant

/-!
# `mulDiv` in contracts compiled by `solc`

Contracts that use OpenZeppelin's `Math.mulDiv` (`*.sol` in this directory), read from
snapshots of `solc`'s `irOptimized` output (`scripts/check_openzeppelin_yul.py` compares them with the
compiler). For two of them, the kernel checks that the contract's function table holds the
definition `Ratsol.Yul.MulDiv` is about, which gives what a call does (`HasMulDiv.call_eq`):

- `MulDivOnce`: one division, with the check for a zero divisor inlined;
- `MulDivTwice`: several divisions, through `wrapping_div_uint256`.

`MulDivCeil` (the quotient rounded up) and `MulDivShares` (`mulDiv` next to checked arithmetic and
storage) are proved against specifications in `VC.lean`.

Where every caller passes the same constant, `solc` specializes the function
(`Ratsol.Yul.MulDivConstant`):

- `MulDivConstant`: a division by 10000;
- `MulDivRates`: a function for each of five combinations of constant factors and divisors.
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

def ratesYul : String := include_str "MulDivRates.yul"
def ratesCode : YulContract := yul_runtime% ratesYul
theorem ratesCode_read : readRuntime ratesYul = .ok ratesCode := by kernel_rfl

/-! ## The definitions in the function tables -/

theorem once_mulDiv : onceCode.functions.lookup "fun_mulDiv" = some (mulDivDef .params none divideInline) := by
  kernel_rfl

theorem twice_mulDiv : twiceCode.functions.lookup "fun_mulDiv" =
    some (mulDivDef .params none (divideByCall "wrapping_div_uint256")) := by
  kernel_rfl

theorem twice_wrappingDiv :
    twiceCode.functions.lookup "wrapping_div_uint256" = some wrappingDivDef := by kernel_rfl

/-- Does `code` have `fun_mulDiv` with the definition `f`? Evaluated, to test that it does not. -/
def hasMulDiv (code : YulContract) (f : FunctionDefinition) : Bool :=
  code.functions.lookup "fun_mulDiv" == some f

#guard hasMulDiv onceCode (mulDivDef .params none divideInline)
#guard hasMulDiv twiceCode (mulDivDef .params none (divideByCall "wrapping_div_uint256"))
#guard hasMulDiv ceilCode (mulDivDef .params none divideInline)
#guard hasMulDiv sharesCode (mulDivDef .params none (divideByCall "checked_div_uint256"))
#guard !hasMulDiv onceCode (mulDivDef .params none (divideByCall "wrapping_div_uint256"))
#guard !hasMulDiv constantCode (mulDivDef .params none divideInline)
#guard !hasMulDiv constantCode (mulDivDef .params none (divideByCall "wrapping_div_uint256"))

/-! ## Calls -/

/-- `mulDiv(x, y, 10000)` in the code `solc` specializes for the divisor, run by the interpreter. -/
def feeOf (x y : Nat) : Option Nat :=
  match call 60 [.ofNat x, .ofNat y] (some "fun_mulDiv") .none
      (txStateWith constantCode ∅ (.ofNat 1) (.ofNat 0) .empty) with
  | .ok (_, [r]) => some r.toNat
  | _ => none

#guard feeOf 123456 789 == some (123456 * 789 / 10000)
#guard feeOf (2 ^ 256 - 1) 9999 == some ((2 ^ 256 - 1) * 9999 / 10000)
#guard feeOf (2 ^ 255 + 12345) 19999 == some ((2 ^ 255 + 12345) * 19999 / 10000)
#guard feeOf (2 ^ 256 - 1) 10001 == none

private theorem toNat_of_lt {v : Nat} (h : v < 2 ^ 256) : (UInt256.ofNat v).toNat = v := by
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- The code a call from the start of a transaction runs in. -/
private theorem accountCode (code : YulContract) (σ : Storage) (caller : AccountAddress)
    (value : UInt256) (cd : ByteArray) :
    ((txStateWith code σ caller value cd).sharedState.accountMap.find?
      (txStateWith code σ caller value cd).sharedState.executionEnv.codeOwner).map
        (fun a => Option.none.getD a.code) = some code := by
  exact (congrArg (Option.map _) (RBTree.RBMap.find?_insert_of_eq _
    (show compare contractAddr contractAddr = .eq by simp))).trans rfl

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

theorem once_call : MulDivSpec onceCode := fun _ _ _ _ x y d hx hy hd =>
  HasMulDiv.call_eq (.inline .params none once_mulDiv rfl) (by decide)
    (.argument _ (toNat_of_lt hx) (.argument _ (toNat_of_lt hy) (.argument _ (toNat_of_lt hd) .nil)))
    (accountCode ..)

#assert_proved once_call

theorem twice_call : MulDivSpec twiceCode := fun _ _ _ _ x y d hx hy hd =>
  HasMulDiv.call_eq (.byCall .params none _ twice_mulDiv twice_wrappingDiv rfl) (by decide)
    (.argument _ (toNat_of_lt hx) (.argument _ (toNat_of_lt hy) (.argument _ (toNat_of_lt hd) .nil)))
    (accountCode ..)

#assert_proved twice_call

end RatsolTest.MulDiv
