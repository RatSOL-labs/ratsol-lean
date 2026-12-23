import Lean.Elab.Eval
import Ratsol.Solc.Artifacts

/-!
# Bytecode from `solc`'s output, as Lean terms

`solc_bytecode% text "C" "bytecode"` reads the bytecode `solc` gave contract `C` under
`evm.bytecode.object` (or `"deployedBytecode"` for the runtime bytecode) in the standard JSON output
`text`, while elaborating, and produces it as a `ByteArray` literal. The kernel can then compute
with it, as a deployment of creation code needs. `solcBytecode` is the same reading as a function,
so a check that runs it on the same text can confirm the literal.
-/

namespace Ratsol.Solc

open Lean Elab Term Meta

/-- The bytecode `solc` gave contract `name` under `evm.<key>.object` in the standard JSON output
    `text`, in whichever source file declares the contract. -/
def solcBytecode (text name key : String) : Except String ByteArray := do
  let sources ← (← (← Json.parse text).getObjVal? "contracts").getObj?
  match sources.toList.findSome? fun (_, cs) => (cs.getObjVal? name).toOption with
  | some c => readBytecode c key
  | none => .error s!"no contract {name}"

/-- `solc_bytecode% text "C" "bytecode"`: the bytecode `solcBytecode text "C" "bytecode"` gives,
    as a literal. `text` must be a closed `String` term. -/
elab "solc_bytecode% " t:term:max name:str key:str : term => do
  let text ← unsafe evalTerm String (mkConst ``String) t
  match solcBytecode text name.getString key.getString with
  | .error e => throwError "solc_bytecode%: {e}"
  | .ok b =>
    return mkApp (mkConst ``ByteArray.mk) (← mkArrayLit (mkConst ``UInt8) (b.toList.map toExpr))

end Ratsol.Solc
