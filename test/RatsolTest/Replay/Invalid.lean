import Ratsol.Replay.Replay
import Ratsol.Yul.Lower

/-!
# Replaying a call that ends in `invalid`

Such a call reverts, so it meets a specification whose `reverts_if` holds, and breaks one whose
`reverts_if` does not hold the way a `revert` without data does.
-/

namespace RatsolTest.Replay.Invalid

open Ratsol.Replay

/-- The verdict on a call to a contract that writes to slot 0 and then runs `invalid`, with
    `reverts_if` as given and no other clause. -/
def verdict (revertsIf : Ratsol.Spec.Formula) : Except String Verdict := do
  let code ← Ratsol.Yul.readRuntime
    "object \"C\" { code { } object \"C_deployed\" { code { sstore(0, 1) invalid() } } }"
  return replay code ⟨"C", none, [], [], .tt, false, false, none⟩ ⟨"f", [], [], .selector 0, .tt, revertsIf, .tt, [], .tt, [], none⟩
    { caller := 0, value := .ofNat 0, args := [], storage := [] }

#guard verdict .tt matches .ok .holds
#guard match verdict .ff with
  | .ok (.violated (.reverted d)) => d.size == 0
  | _ => false

end RatsolTest.Replay.Invalid
