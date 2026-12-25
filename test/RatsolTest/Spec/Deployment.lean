import Ratsol.Spec.Deployment
import RatsolTest.Range.Code
import RatsolTest.Tally.Code
import RatsolTest.Vault.Code

/-!
# Deployments from `solc`'s output

`deployment` runs a contract's creation code with nothing written for the contract. Here it runs on
three examples' snapshots, evaluated when the file is built: without constructor arguments, with a
`uint256` and with a `uint128`.
-/

namespace RatsolTest.Spec.Deployment

open EvmYul Ratsol.Yul Ratsol.Spec

def caller : AccountAddress := .ofUInt256 (.ofNat 0xA11CE)

/-- How the deployment by `caller` ends: the words in slots 0, 1 and 2, or whether it reverted. -/
def outcome (yul : String) (creation runtime : ByteArray) (value : Nat) (args : List Nat) :
    Except String (List Nat) := do
  let r := (← deployment yul creation runtime) caller (.ofNat value) args
  match storageAfter r with
  | some σ => return [0, 1, 2].map fun k => slotWord σ (.ofNat k)
  | none => throw (if callReverted r then "reverted" else "failed")

def errorOf {α : Type} : Except String α → Option String
  | .ok _ => none
  | .error e => some e

open Vault in
#guard (outcome vaultYul vaultCreationBytes vaultRuntimeBytes 0 []).toOption == some [0, 0, 0]
open Vault in
#guard errorOf (outcome vaultYul vaultCreationBytes vaultRuntimeBytes 1 []) == some "reverted"

-- `cap` in slot 2; without its argument the constructor reverts.
open Tally in
#guard (outcome tallyYul tallyCreationBytes tallyRuntimeBytes 0 [7]).toOption == some [0, 0, 7]
open Tally in
#guard errorOf (outcome tallyYul tallyCreationBytes tallyRuntimeBytes 0 []) == some "reverted"

-- `low` and `high` in slot 0, `keeper` in slot 1; a word that is not a `uint128` reverts.
open Range in
#guard (outcome rangeYul rangeCreationBytes rangeRuntimeBytes 0 [7]).toOption
  == some [7 * 2 ^ 128 + 7, 0xA11CE, 0]
open Range in
#guard errorOf (outcome rangeYul rangeCreationBytes rangeRuntimeBytes 0 [2 ^ 128]) == some "reverted"

-- Bytecode from another compilation, or text that is not `solc`'s, is an error.
#guard errorOf (outcome Vault.vaultYul Vault.vaultCreationBytes Tally.tallyRuntimeBytes 0 [])
  == some "the runtime bytecode is not at the end of the creation bytecode"
#guard (deployment "" Vault.vaultCreationBytes Vault.vaultRuntimeBytes).toOption.isNone

end RatsolTest.Spec.Deployment
