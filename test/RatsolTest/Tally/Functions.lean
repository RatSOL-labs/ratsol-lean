import RatsolTest.Tally.Code
import Ratsol

/-!
# Tally example: its Yul functions, called directly

Symbolic execution runs calls of Yul functions (`execCall`, `evalCall`, `call`): it looks the
function up in the contract's function table, runs its body in a fresh variable scope, and reads its
return variables.
These theorems call Tally's two functions with symbolic arguments from a statement
`let r := f(a, b)`, on any storage and caller:

- `funMin`: `fun_min(a, b)` returns `min a b`. Its body returns early with `leave` when `a < b`;
  the theorem checks that `leave` ends the function with the value assigned before it, and that
  the statement after the `if` does not run.
- `checkedAddFits`: `checked_add_uint256(a, b)` returns `a + b` when it fits in 256 bits.
- `checkedAddOverflowReverts`: it reverts with `Panic(0x11)` otherwise (`solc`'s panic block,
  `Ratsol.Yul.Checked`).

The three are proved by symbolic execution alone (`vc_prove`): the statement, its result and the
revert data are tagged `vc_unfold`, and `vc_loop` splits at `fun_min`'s `if`.
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Yul

/-- `let r := f(a, b)`. -/
@[vc_unfold] def callFn (f : String) (a b : Nat) : Stmt :=
  .Let ["r"] (some (.Call (.inr f) [.Lit (.ofNat a), .Lit (.ofNat b)]))

/-- The value of `r` after a statement that ended normally; `none` otherwise. -/
@[vc_unfold] def resultR : Except EvmYul.Yul.Exception EvmYul.Yul.State → Option UInt256
  | .ok (.Ok _ store) => store.lookup "r"
  | _ => none

/-- The revert data, if the statement ended with `Revert`. -/
@[vc_unfold] def revertDataOf : Except EvmYul.Yul.Exception EvmYul.Yul.State → Option ByteArray
  | .error (.Revert d) => some d
  | _ => none

/-- `fun_min(a, b)` is `min a b`. -/
theorem funMin (σ : Storage) (caller : AccountAddress) (a b : Nat) (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) :
    resultR (exec 20 (callFn "fun_min" a b) .none (txStateWith tallyCode σ caller ⟨0⟩ .empty))
      = some (.ofNat (min a b)) := by
  vc_prove

#assert_proved funMin

/-- `checked_add_uint256(a, b)` is `a + b` when the sum fits. -/
theorem checkedAddFits (σ : Storage) (caller : AccountAddress) (a b : Nat) (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) (h : a + b < 2 ^ 256) :
    resultR (exec 20 (callFn "checked_add_uint256" a b) .none
      (txStateWith tallyCode σ caller ⟨0⟩ .empty)) = some (.ofNat (a + b)) := by
  vc_prove

#assert_proved checkedAddFits

/-- `checked_add_uint256(a, b)` reverts with `Panic(0x11)` when the sum does not fit. -/
theorem checkedAddOverflowReverts (σ : Storage) (caller : AccountAddress) (a b : Nat)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : 2 ^ 256 ≤ a + b) :
    revertDataOf (exec 20 (callFn "checked_add_uint256" a b) .none
      (txStateWith tallyCode σ caller ⟨0⟩ .empty)) = some (Ratsol.Abi.panicData Ratsol.Abi.panicOverflow) := by
  vc_prove

#assert_proved checkedAddOverflowReverts

end RatsolTest.Tally
