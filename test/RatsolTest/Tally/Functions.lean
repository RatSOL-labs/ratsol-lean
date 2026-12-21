import RatsolTest.Tally.Code
import Ratsol

/-!
# Tally example: its Yul functions, called directly

`yul_exec` runs calls of Yul functions (`execCall`, `evalCall`, `call`): it looks the function up in
the contract's function table, runs its body in a fresh variable scope, and reads its return variables.
These theorems call Tally's two functions with symbolic arguments from a statement
`let r := f(a, b)`, on any storage and caller:

- `funMin`: `fun_min(a, b)` returns `min a b`. Its body returns early with `leave` when `a < b`;
  the theorem checks that `leave` ends the function with the value assigned before it, and that
  the statement after the `if` does not run.
- `checkedAddFits`: `checked_add_uint256(a, b)` returns `a + b` when it fits in 256 bits.
- `checkedAddOverflowReverts`: it reverts with `Panic(0x11)` otherwise (`solc`'s panic block,
  `Ratsol.Yul.Checked`).
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Yul

/-- `let r := f(a, b)`. -/
def callFn (f : String) (a b : Nat) : Stmt :=
  .Let ["r"] (some (.Call (.inr f) [.Lit (.ofNat a), .Lit (.ofNat b)]))

/-- The value of `r` after a statement that ended normally; `none` otherwise. -/
def resultR : Except EvmYul.Yul.Exception EvmYul.Yul.State → Option UInt256
  | .ok (.Ok _ store) => store.lookup "r"
  | _ => none

/-- The revert data, if the statement ended with `Revert`. -/
def revertDataOf : Except EvmYul.Yul.Exception EvmYul.Yul.State → Option ByteArray
  | .error (.Revert d) => some d
  | _ => none

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `fun_min(a, b)` is `min a b`. -/
theorem funMin (σ : Storage) (caller : AccountAddress) (a b : Nat) (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) :
    resultR (exec 20 (callFn "fun_min" a b) .none (txStateWith tallyCode σ caller ⟨0⟩ .empty))
      = some (.ofNat (min a b)) := by
  have ha' : a % 2 ^ 256 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hb
  simp only [Nat.reducePow] at ha' hb'
  simp only [resultR, callFn, txStateWith, tallyCode]
  by_cases h : a < b
  · have hm : min a b = a := Nat.min_eq_left (by omega)
    yul_exec [ha', hb', h, hm]
  · have hm : min a b = b := Nat.min_eq_right (by omega)
    yul_exec [ha', hb', h, hm]

#assert_proved funMin

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `checked_add_uint256(a, b)` is `a + b` when the sum fits. -/
theorem checkedAddFits (σ : Storage) (caller : AccountAddress) (a b : Nat) (ha : a < 2 ^ 256)
    (hb : b < 2 ^ 256) (h : a + b < 2 ^ 256) :
    resultR (exec 20 (callFn "checked_add_uint256" a b) .none
      (txStateWith tallyCode σ caller ⟨0⟩ .empty)) = some (.ofNat (a + b)) := by
  have ha' : a % 2 ^ 256 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hb
  have hs : (a + b) % 2 ^ 256 = a + b := Nat.mod_eq_of_lt h
  have hov := add_overflow_eq_false a b ha hb h
  simp only [Nat.reducePow] at ha' hb' hs hov
  simp only [resultR, callFn, txStateWith, tallyCode]
  yul_exec [ha', hb', hs, hov]

#assert_proved checkedAddFits

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `checked_add_uint256(a, b)` reverts with `Panic(0x11)` when the sum does not fit. -/
theorem checkedAddOverflowReverts (σ : Storage) (caller : AccountAddress) (a b : Nat)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (h : 2 ^ 256 ≤ a + b) :
    revertDataOf (exec 20 (callFn "checked_add_uint256" a b) .none
      (txStateWith tallyCode σ caller ⟨0⟩ .empty)) = some (Ratsol.Abi.panicData Ratsol.Abi.panicOverflow) := by
  have ha' : a % 2 ^ 256 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hb
  have hov := add_overflow_eq_true a b ha hb h
  simp only [Nat.reducePow] at ha' hb' hov
  simp only [revertDataOf, callFn, txStateWith, tallyCode]
  yul_exec [ha', hb', hov]
  rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
      = Ratsol.Abi.panicSelector * 2 ^ 224 from rfl]
  exact Ratsol.Abi.panic_H_return _ Ratsol.Abi.panicOverflow

#assert_proved checkedAddOverflowReverts

end RatsolTest.Tally
