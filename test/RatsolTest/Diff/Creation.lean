import RatsolTest.Diff.Case
import Ratsol.Yul.Deploy
import Ratsol.Yul.Elab

/-!
# Differential cases: creation code

A `CreationCase` is a Yul object `C` with one nested object `C_deployed`, the shape of `solc`'s
output, and one deployment of it: constructor arguments, caller and value. Creation code reads its
own bytes (`codesize`, `codecopy`, `datasize`, `dataoffset`, `datacopy`), so the Lean side needs the
bytecode `solc` assembles. The test therefore runs in two steps: `lake exe yulDiff objects` prints
the objects, `difftest/compile_objects.py` compiles them, and `lake exe yulDiff COMPILED` runs each
deployment with those bytes (`Ratsol.Yul.deployStateWith`, data objects from
`Ratsol.Yul.creationObjects`) before the EVM deploys the same bytecode.

No case reads `address()`: the EVM deploys at an address of its choosing, Lean at `contractAddr`.
-/

namespace RatsolTest.Diff

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul Lean

structure CreationCase where
  name : String
  /-- The code block of object `C`: the creation code. -/
  creation : String
  /-- The code block of object `C_deployed`: the runtime code it deploys. -/
  runtime : String := "{ sstore(0, 1) }"
  /-- The ABI-encoded constructor arguments, appended to the creation bytecode. -/
  args : ByteArray := .empty
  caller : Nat := 0xCA11E2
  value : Nat := 0

namespace CreationCase

def runtimeText (c : CreationCase) : String :=
  "object \"C_deployed\" {\n code " ++ c.runtime ++ "\n}\n"

def yulText (c : CreationCase) : String :=
  "object \"C\" {\n code " ++ c.creation ++ "\n" ++ c.runtimeText ++ "}\n"

/-- The object and its nested object, for `difftest/compile_objects.py`. -/
def objectJson (c : CreationCase) : Json :=
  Json.mkObj [("name", c.name), ("yul", c.yulText), ("runtimeYul", c.runtimeText)]

/-- The deployment on EVMYulLean, given the creation and runtime bytecode `solc` assembled. -/
def run (c : CreationCase) (creation runtime : ByteArray) :
    Except String (Except Yul.Exception (Yul.State × List Ast.Literal)) := do
  let code ← readCreation c.yulText
  let objects ← creationObjects "C" "C_deployed" creation runtime
  return callDispatcher DiffCase.fuel .none
    (deployStateWith code (creation ++ c.args) objects (AccountAddress.ofUInt256 (.ofNat c.caller))
      (.ofNat c.value))

/-- The case for `difftest/gen.py`: the bytecode, the deployment and EVMYulLean's outcome. -/
def toJson (c : CreationCase) (creation runtime : ByteArray) : Json :=
  let lean := match c.run creation runtime with
    | .ok r => outcomeJson r
    | .error e => Json.mkObj [("status", s!"error: {e}")]
  Json.mkObj
    [ ("name", c.name)
    , ("kind", "deploy")
    , ("creation", hexBytes creation)
    , ("args", hexBytes c.args)
    , ("caller", hexNat c.caller)
    , ("value", hexNat c.value)
    , ("lean", lean) ]

end CreationCase

namespace Creation

/-- The constructor code `solc` emits for one `uint256` argument (`Tally`, `Token`): the arguments
    are the code's bytes after the creation bytecode. -/
def readOneArg : String :=
  "let programSize := datasize(\"C\")
    let argSize := sub(codesize(), programSize)
    codecopy(128, programSize, argSize)
    if slt(argSize, 32) { revert(0, 0) }"

/-- Copy the runtime object to memory at 0 and return it, as `solc` ends creation code. -/
def returnRuntime : String :=
  "let n := datasize(\"C_deployed\")
    datacopy(0, dataoffset(\"C_deployed\"), n)
    return(0, n)"

def word (n : Nat) : ByteArray := (UInt256.ofNat n).toByteArray

def cases : List CreationCase := [
  { name := "deployStoresCaller"
    creation := "{ sstore(0, caller()) " ++ returnRuntime ++ " }" },
  { name := "deployReadsArgument"
    creation := "{ " ++ readOneArg ++ " sstore(2, mload(128)) " ++ returnRuntime ++ " }"
    args := word 42 },
  { name := "deployMissingArgumentReverts"
    creation := "{ " ++ readOneArg ++ " sstore(2, mload(128)) " ++ returnRuntime ++ " }"
    args := ⟨#[1, 2, 3]⟩ },
  { name := "deploySizesAndOffsets"
    creation := "{ sstore(0, codesize()) sstore(1, datasize(\"C\")) sstore(2, datasize(\"C_deployed\"))
      sstore(3, dataoffset(\"C_deployed\")) sstore(4, dataoffset(\"C\")) " ++ returnRuntime ++ " }"
    args := word 7 ++ word 8 },
  { name := "deployCodecopyPastEnd"
    creation := "{ codecopy(0, sub(codesize(), 4), 32) sstore(0, mload(0))
      codecopy(32, add(codesize(), 100), 32) sstore(1, add(mload(32), 1)) " ++ returnRuntime ++ " }"
    args := ⟨#[0xde, 0xad, 0xbe, 0xef]⟩ },
  { name := "deployPartOfRuntime"
    creation := "{ datacopy(0, add(dataoffset(\"C_deployed\"), 1), 3) return(0, 3) }"
    runtime := "{ sstore(0x0102, 0x0304) }" },
  { name := "deployPayable"
    creation := "{ sstore(0, callvalue()) " ++ returnRuntime ++ " }"
    value := 5 },
  { name := "deployRevertsWithData"
    creation := "{ if callvalue() { mstore(0, 0x1234) revert(30, 2) } " ++ returnRuntime ++ " }"
    value := 1 },
  { name := "deployInvalidReverts"
    creation := "{ sstore(0, 1) if callvalue() { invalid() } " ++ returnRuntime ++ " }"
    value := 1 },
  -- The code takes the runtime object's offset: if nothing does, the assembler leaves the object
  -- out, it is not at the end of the creation bytecode, and `creationObjects` refuses the case.
  { name := "deployStopIsEmptyCode"
    creation := "{ sstore(0, dataoffset(\"C_deployed\")) stop() }" }
]

end Creation

end RatsolTest.Diff
