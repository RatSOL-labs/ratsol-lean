import Ratsol.Replay.Replay
import Ratsol.Axioms
import Ratsol.Tactic.KernelRfl
import Ratsol.Yul.Lower

/-!
# Replaying a counterexample

What the kernel can check of `Ratsol.Replay.replay` without running a contract: arguments must be
values of their types, a returned word must be the encoding of a value of the function's type, the
counterexample must give each ghost variable a value and the invariant must hold before the call,
and a `violated` verdict refutes the statement (`replay_violated`). The replays of the mutants run as
compiled code, keccak256 included: `lake exe counterexampleReplays`. Small contracts that need no
keccak256 are replayed here, by `#guard`: a call that runs out of fuel is `unknown`, and one that fails
in another way is still `violated`.
-/

namespace RatsolTest.Replay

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
    (match replay code ⟨"C", none, [], [("n", 0)], .le (.lit 1) (.ghost 0), false, false, none⟩
        ⟨"f", [], [], .selector 0, .tt, .ff, .tt, [.add (.ghost 0) (.lit 1)], .tt, [], none⟩
        { caller := 0, value := .ofNat 0, args := [], storage := [] } with
      | .notACall _ => true
      | _ => false) = true := by
  kernel_rfl
example (code : Yul.Ast.YulContract) :
    (match replay code ⟨"C", none, [], [("n", 0)], .le (.lit 1) (.ghost 0), false, false, none⟩
        ⟨"f", [], [], .selector 0, .tt, .ff, .tt, [.add (.ghost 0) (.lit 1)], .tt, [], none⟩
        { caller := 0, value := .ofNat 0, args := [], storage := [], ghosts := [0] } with
      | .notACall _ => true
      | _ => false) = true := by
  kernel_rfl

/-! ## Running out of fuel -/

/-- The verdict on calling a function on the contract whose runtime code is `body`, with `reverts_if`
    as given and no other clause. -/
def verdict (body : String) (revertsIf : Ratsol.Spec.Formula) : String :=
  match Ratsol.Yul.readRuntime
      s!"object \"C\" \{ code \{ } object \"C_deployed\" \{ code \{ {body} } } }" with
  | .error e => s!"does not read: {e}"
  | .ok code =>
    match replay code ⟨"C", none, [], [], .tt, false, false, none⟩
        ⟨"f", [], [], .selector 0, .tt, revertsIf, .tt, [], .tt, [], none⟩
        { caller := 0, value := .ofNat 0, args := [], storage := [] } with
    | .violated .notReverted => "violated: not reverted"
    | .violated .failed => "violated: failed"
    | .violated _ => "violated in another way"
    | .holds => "holds"
    | .unknown why => s!"unknown: {why}"
    | .notACall why => s!"not a call: {why}"

/-- Goes through a loop `n` times. -/
def loop (n : Nat) : String :=
  s!"let i := 0 for \{ } lt(i, {n}) \{ i := add(i, 1) } \{ } sstore(0, 1)"

/-- Calls itself `n` deep. -/
def recursion (n : Nat) : String :=
  s!"sstore(0, down({n})) function down(n) -> r \{ r := 1 if n \{ r := down(sub(n, 1)) } }"

-- a call that ends within the fuel is judged by how it ends
#guard verdict (loop 3) .ff == "holds"
#guard verdict (loop 3) .tt == "violated: not reverted"
#guard verdict (recursion 3) .ff == "holds"
#guard verdict (recursion 3) .tt == "violated: not reverted"
-- one that runs out of it is not, whether or not `reverts_if` holds
#guard verdict (loop 200) .ff == "unknown: the call runs out of fuel"
#guard verdict (loop 200) .tt == "unknown: the call runs out of fuel"
#guard verdict (recursion 200) .ff == "unknown: the call runs out of fuel"
#guard verdict (recursion 200) .tt == "unknown: the call runs out of fuel"
-- another exception, here for a builtin with too few arguments, is still a violation
#guard verdict "pop(add(1))" .ff == "violated: failed"

/-- The verdict on calling a function that stores 1 if the contract is at the address the immutable
    with the word `7` holds, for a contract at 5 whose immutable holds `word`. `own` and `imms` say
    whether the theorems are about any address and any immutables. -/
def deployedVerdict (word : Nat) (own imms : Bool) : String :=
  match Ratsol.Yul.readRuntime "object \"C\" { code { } object \"C_deployed\" { code {
      if iszero(eq(loadimmutable(\"1\"), address())) { revert(0, 0) } sstore(0, 1) } } }" with
  | .error e => s!"does not read: {e}"
  | .ok code =>
    match replay code ⟨"C", none, [], [], .tt, own, imms, none⟩
        ⟨"f", [], [], .selector 0, .tt, .ff, .eq (.immutable (Ratsol.Yul.Lower.immutableWord 1)) .self, [], .tt, [], none⟩
        { caller := 0, value := .ofNat 0, args := [], storage := [], self := 5,
          immutables := [(Ratsol.Yul.Lower.immutableWord 1, word)] } with
    | .violated (.reverted _) => "violated: reverted"
    | .violated _ => "violated in another way"
    | .holds => "holds"
    | .unknown why => s!"unknown: {why}"
    | .notACall why => s!"not a call: {why}"

#guard deployedVerdict 5 true true == "holds"
#guard deployedVerdict 6 true true == "violated: reverted"
-- the theorems must be about that address and those values
#guard deployedVerdict 5 false true == "not a call: the theorem is about a contract at another address"
#guard deployedVerdict 5 true false == "not a call: the contract has no immutables"

#assert_proved Ratsol.Replay.replay_violated

end RatsolTest.Replay
