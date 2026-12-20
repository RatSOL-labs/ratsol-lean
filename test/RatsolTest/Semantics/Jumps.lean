import Ratsol
import RatsolTest.Owner.Code

/-!
# Regression: `break`, `continue`, `leave` and `switch` without `default`

EVMYulLean before `ratsol-v0.4` kept running a block after `break`, `continue` or `leave`, on a
checkpoint state where `sstore` raised `StaticModeViolation`. Its `<s ... >` notation also gave a
`switch` without `default` the default `{ break }`. Each program below succeeds on the EVM (see the
differential test in `difftest/`) and failed with `StaticModeViolation` before the fix. These
theorems pin the corrected behaviour: the statement after a jump does not run, and the statement
after a `switch` that matches nothing does. The fix is in how a block runs, so the jumps are stated on a
block; `difftest/` covers them inside loops and functions.
-/

namespace RatsolTest.Semantics

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest.Owner Ratsol.Yul

/-- The word in the contract's slot 0 after a statement that ended normally (0 if absent); `none` if
it raised an exception or ended in `break`, `continue` or `leave`. -/
def slot0 : Except Exception State → Option UInt256
  | .ok (.Ok shared _) =>
      (shared.accountMap.find? contractAddr).map
        (fun acc => (acc.storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0))
  | _ => none

def switchNoMatchThenStore : Stmt := <s {
    switch 2
    case 1 { sstore(0, 1) }
    sstore(0, 5)
  } >

/-- A jump inside an `if`, followed by a write in the enclosing block. -/
def jumpThenStore (jump : Stmt) : Stmt :=
  .Block [.If (.Lit ⟨1⟩) [jump], <s sstore(0, 5) >]

/-- No case matches and there is no `default`, so the `switch` does nothing and the `sstore` after
it runs. With `default { break }`, the block would end at the `break` instead. -/
theorem switchNoMatchFallsThrough (σ : Storage) (caller : AccountAddress) :
    slot0 (exec 50 switchNoMatchThenStore .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = some (UInt256.ofNat 5) := by
  simp only [slot0, switchNoMatchThenStore, txStateWith]
  yul_exec
  exact Ratsol.Yul.Account.getD_find?_updateStorage _ _ _

#assert_proved switchNoMatchFallsThrough

/-- The block ends at the `break` with the state it had there: the `sstore` after it does not run. -/
theorem blockStopsAtBreak (σ : Storage) (caller : AccountAddress) :
    exec 50 (jumpThenStore .Break) .none (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)
      = .ok (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty).setBreak := by
  simp only [jumpThenStore, txStateWith]
  yul_exec

#assert_proved blockStopsAtBreak

/-- The block ends at the `continue` with the state it had there. -/
theorem blockStopsAtContinue (σ : Storage) (caller : AccountAddress) :
    exec 50 (jumpThenStore .Continue) .none (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)
      = .ok (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty).setContinue := by
  simp only [jumpThenStore, txStateWith]
  yul_exec

#assert_proved blockStopsAtContinue

/-- The block ends at the `leave` with the state it had there. -/
theorem blockStopsAtLeave (σ : Storage) (caller : AccountAddress) :
    exec 50 (jumpThenStore .Leave) .none (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)
      = .ok (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty).setLeave := by
  simp only [jumpThenStore, txStateWith]
  yul_exec

#assert_proved blockStopsAtLeave

end RatsolTest.Semantics
