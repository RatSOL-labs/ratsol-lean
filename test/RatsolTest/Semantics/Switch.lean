import Ratsol
import RatsolTest.Owner.Code

/-!
# Regression: `switch` runs only the matching case

EVMYulLean before `ratsol-v0.2` executed every case and the default eagerly, and returned the
default's error even when a case matched: `switch 1 case 1 { sstore(0, 5) } default { revert(0, 0) }`
reverted, while the EVM stores 5 and succeeds. These theorems pin the corrected behaviour.
-/

namespace RatsolTest.Semantics

open EvmYul EvmYul.Yul EvmYul.Yul.Ast RatsolTest.Owner Ratsol.Yul

def matchingCaseRevertingDefault : Stmt := <s {
    switch 1
    case 1 { sstore(0, 5) }
    default { revert(0, 0) }
  } >

def noMatchRevertingDefault : Stmt := <s {
    switch 2
    case 1 { sstore(0, 5) }
    default { revert(0, 0) }
  } >

/-- `true` iff execution ended in `Revert`. -/
def reverted : Except Exception State → Bool
  | .error (.Revert _) => true
  | _ => false

theorem matchingCaseIgnoresDefault (σ : Storage) (caller : AccountAddress) :
    reverted (exec 50 matchingCaseRevertingDefault .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = false := by
  simp only [reverted, matchingCaseRevertingDefault, txStateWith]
  yul_exec

#assert_proved matchingCaseIgnoresDefault

theorem noMatchRunsDefault (σ : Storage) (caller : AccountAddress) :
    reverted (exec 50 noMatchRevertingDefault .none
      (txStateWith ownerCode σ caller ⟨0⟩ ByteArray.empty)) = true := by
  simp only [reverted, noMatchRevertingDefault, txStateWith]
  yul_exec

#assert_proved noMatchRunsDefault

end RatsolTest.Semantics
