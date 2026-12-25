import Ratsol.Spec.Lemmas
import Ratsol.Yul.Deploy

/-!
# A deployment of what `solc` compiled

`deployment yul creation runtime` is the deployment of a contract, for any contract, from `solc`'s
output alone: `yul` is its `irOptimized` text, and `creation` and `runtime` are its creation and
runtime bytecode from the same compilation. The creation code is the one `readCreation` reads from
the text, the data objects are the ones `solcObjects` takes from the bytecode, and the code sees the
creation bytecode followed by the ABI encoding of the arguments. It is an error if the text or the
bytecode cannot be read.
-/

namespace Ratsol.Spec

open EvmYul EvmYul.Yul Ratsol.Abi Ratsol.Yul

/-- The deployment of the contract with `irOptimized` text `yul`, creation bytecode `creation` and
runtime bytecode `runtime`: its outcome for a caller, a value and constructor arguments, run with
fuel 100 as calls are (`Ratsol.Spec.call`). -/
def deployment (yul : String) (creation runtime : ByteArray) :
    Except String (AccountAddress → UInt256 → List Nat → Outcome) := do
  let code ← readCreation yul
  let objects ← solcObjects yul creation runtime
  return fun caller value args =>
    callDispatcher 100 .none (deployStateWith code (creation ++ abiWords args) objects caller value)

/-- `deployment` from the creation code and the data objects read separately. -/
theorem deployment_eq {yul : String} {creation runtime : ByteArray} {code : Ast.YulContract}
    {objects : List DataObject} (hcode : readCreation yul = .ok code)
    (hobjects : solcObjects yul creation runtime = .ok objects) :
    deployment yul creation runtime = .ok fun caller value args =>
      callDispatcher 100 .none
        (deployStateWith code (creation ++ abiWords args) objects caller value) := by
  unfold deployment
  rw [hcode, hobjects]
  rfl

end Ratsol.Spec
