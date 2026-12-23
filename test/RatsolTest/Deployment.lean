import Ratsol.Yul.Deploy
import Ratsol.Solc.Artifacts
import RatsolTest.Outcome

/-!
# Deployments in the concrete scenarios

A scenario deploys an example the way the EVM does: the creation code (`readCreation` of the
`irOptimized` snapshot) runs on the creation bytecode from the `solc` output snapshot next to it,
followed by the ABI-encoded constructor arguments. The deployment succeeds only if the creation code
returns exactly the runtime bytecode of the same snapshot. The calls after it run the runtime contract
on the storage the constructor left.
-/

namespace RatsolTest

open Lean EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- What `solc` compiled for one contract: its `irOptimized` output and its bytecode. -/
structure Compiled where
  yul : String
  creation : ByteArray
  runtime : ByteArray

/-- The bytecode of contract `name` in the `solc` output snapshot at `path`, with its `irOptimized`
    output `yul`. -/
def loadCompiled (path name yul : String) : IO Compiled := do
  let text ← IO.FS.readFile path
  let entry : Except String Json := do
    let sources ← (← (← Json.parse text).getObjVal? "contracts").getObj?
    match sources.toList.findSome? fun (_, cs) => (cs.getObjVal? name).toOption with
    | some c => pure c
    | none => .error s!"no contract {name}"
  match entry >>= fun c => do
      return { yul, creation := ← Ratsol.Solc.readBytecode c "bytecode",
               runtime := ← Ratsol.Solc.readBytecode c "deployedBytecode" } with
  | .ok c => pure c
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- One deployment of `c` by `caller` with `value` wei and the constructor arguments `args`: the
    storage the constructor left, or the outcome as the scenarios print it (`Revert` with its data,
    or what went wrong). -/
def deploy (c : Compiled) (code : YulContract) (caller value : Nat) (args : ByteArray := .empty) :
    Except String Storage := do
  let objects ← solcObjects c.yul c.creation c.runtime
  let r := callDispatcher 1000 .none
    (deployStateWith code (c.creation ++ args) objects (AccountAddress.ofUInt256 (.ofNat caller))
      (.ofNat value))
  match r, deployedCode r, storageAfter r with
  | .error (.Revert d), _, _ => .error (showRevert d)
  | _, some returned, some storage =>
    if returned == c.runtime then .ok storage
    else .error s!"deployed {hexOfBytes returned}, not the runtime bytecode"
  | .error e, _, _ => .error s!"error {repr e}"
  | .ok _, _, _ => .error "no account"

/-- `k` applied to the storage a deployment left (see `deploy`), or the deployment's outcome if it
    failed. -/
def deployThen (c : Compiled) (code : YulContract) (caller value : Nat) (args : ByteArray)
    (k : Storage → String) : String :=
  match deploy c code caller value args with
  | .ok storage => k storage
  | .error e => e

/-- The ABI encoding of static constructor arguments: one 32-byte word each. -/
def abiWords (xs : List Nat) : ByteArray :=
  xs.foldl (fun b x => b ++ (UInt256.ofNat x).toByteArray) .empty

end RatsolTest
