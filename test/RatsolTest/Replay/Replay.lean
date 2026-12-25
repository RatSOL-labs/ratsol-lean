import Ratsol.Replay.Replay
import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl

/-!
# Replaying a counterexample

What the kernel can check of `Ratsol.Replay.replay` without running a contract: arguments must be
values of their types, a returned word must be the encoding of a value of the function's type, the
counterexample must give each ghost variable a value and the invariant must hold before the call,
and a `violated` verdict refutes the statement (`replay_violated`). The replays themselves run as compiled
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
-- a `bytes4` is at the high end of the word, and the bytes below it are 0
example : returnedValue? (.fixedBytes 4) (UInt256.ofNat (0x12345678 * 2 ^ 224)).toByteArray
    = some 0x12345678 := by kernel_rfl
example : returnedValue? (.fixedBytes 4) (UInt256.ofNat 0x12345678).toByteArray = none := by kernel_rfl
example : returnedValue? (.fixedBytes 4) (UInt256.ofNat (0x12345678 * 2 ^ 224 + 1)).toByteArray
    = none := by kernel_rfl
example : returnedValue? (.fixedBytes 32) (UInt256.ofNat 7).toByteArray = some 7 := by kernel_rfl
-- 31 bytes are not a word
example : returnedValue? (.uint 256) ⟨Array.replicate 31 0⟩ = none := by kernel_rfl

-- A specification with one ghost variable `n`, at 0 when deployed, the invariant `1 <= n`, and
-- `f()`, which adds 1 to `n`. Without a value for `n`, or with `n = 0`, where the invariant fails,
-- the call is not one the statement is about; the code is not run, whatever it is.
example (code : Yul.Ast.YulContract) :
    (match replay code ⟨"C", none, [], [("n", 0)], .le (.lit 1) (.ghost 0)⟩
        ⟨"f", [], none, 0, .tt, .ff, .tt, [.add (.ghost 0) (.lit 1)]⟩
        { caller := 0, value := .ofNat 0, args := [], storage := [] } with
      | .notACall _ => true
      | _ => false) = true := by
  kernel_rfl
example (code : Yul.Ast.YulContract) :
    (match replay code ⟨"C", none, [], [("n", 0)], .le (.lit 1) (.ghost 0)⟩
        ⟨"f", [], none, 0, .tt, .ff, .tt, [.add (.ghost 0) (.lit 1)]⟩
        { caller := 0, value := .ofNat 0, args := [], storage := [], ghosts := [0] } with
      | .notACall _ => true
      | _ => false) = true := by
  kernel_rfl

#assert_proved Ratsol.Replay.replay_violated

end RatsolTest.Replay.Replay
