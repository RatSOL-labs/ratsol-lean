import Ratsol.Replay.Replay
import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl

/-!
# Replaying a counterexample

What the kernel can check of `Ratsol.Replay.replay` without running a contract: arguments must be
values of their types, a returned word must be the encoding of a value of the function's type, and a
`violated` verdict refutes the statement (`replay_violated`). The replays themselves run as compiled
code, keccak256 included: `lake exe counterexampleReplays`.
-/

namespace RatsolTest.Replay.Replay

open EvmYul Ratsol.Abi Ratsol.Replay

example : argsFit [.address, .uint 256] [2 ^ 160 - 1, 2 ^ 256 - 1] = true := by decide
example : argsFit [.address, .uint 256] [2 ^ 160, 0] = false := by decide
example : argsFit [.bool] [2] = false := by decide
-- one argument too many, or too few
example : argsFit [.bool] [0, 0] = false := by decide
example : argsFit [.bool] [] = false := by decide

-- a returned word is a value of the return type
example : returnedValue? .bool (UInt256.ofNat 1).toByteArray = some 1 := by kernel_rfl
example : returnedValue? .bool (UInt256.ofNat 2).toByteArray = none := by kernel_rfl
example : returnedValue? (.uint 256) (UInt256.ofNat 2).toByteArray = some 2 := by kernel_rfl
-- 31 bytes are not a word
example : returnedValue? (.uint 256) ⟨Array.replicate 31 0⟩ = none := by kernel_rfl

#assert_proved Ratsol.Replay.replay_violated

end RatsolTest.Replay.Replay
