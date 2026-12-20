import Ratsol
import RatsolTest.Owner.Code

/-!
# Regression: `break`, `continue`, `leave` and `switch` without `default`

EVMYulLean before `ratsol-v0.4` kept running a block after `break`, `continue` or `leave`, on a
checkpoint state where `sstore` raised `StaticModeViolation`. Its `<s ... >` notation also gave a
`switch` without `default` the default `{ break }`. Each program below succeeds on the EVM (see the
differential test in `difftest/`) and failed with `StaticModeViolation` before the fix. These
theorems pin the corrected behaviour. The fix is in how a block runs, so the jumps are stated on a
block; `difftest/` covers them inside loops and functions.
-/

namespace RatsolTest.Semantics

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest.Owner

/-- `true` iff execution ended normally, without an exception. -/
def finished : Except Exception State → Bool
  | .ok _ => true
  | _ => false

def switchNoMatchThenStore : Stmt := <s {
    switch 2
    case 1 { sstore(0, 1) }
    sstore(0, 5)
  } >

/-- A jump inside an `if`, followed by a write in the enclosing block. -/
def jumpThenStore (jump : Stmt) : Stmt :=
  .Block [.If (.Lit ⟨1⟩) [jump], <s sstore(0, 5) >]

theorem switchNoMatchFallsThrough (σ : Storage) (caller : AccountAddress) :
    finished (exec 50 switchNoMatchThenStore .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = true := by
  simp only [finished, switchNoMatchThenStore, txStateWith]
  yul_exec

#assert_proved switchNoMatchFallsThrough

theorem blockStopsAtBreak (σ : Storage) (caller : AccountAddress) :
    finished (exec 50 (jumpThenStore .Break) .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = true := by
  simp only [finished, jumpThenStore, txStateWith]
  yul_exec

#assert_proved blockStopsAtBreak

theorem blockStopsAtContinue (σ : Storage) (caller : AccountAddress) :
    finished (exec 50 (jumpThenStore .Continue) .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = true := by
  simp only [finished, jumpThenStore, txStateWith]
  yul_exec

#assert_proved blockStopsAtContinue

theorem blockStopsAtLeave (σ : Storage) (caller : AccountAddress) :
    finished (exec 50 (jumpThenStore .Leave) .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = true := by
  simp only [finished, jumpThenStore, txStateWith]
  yul_exec

#assert_proved blockStopsAtLeave

end RatsolTest.Semantics
