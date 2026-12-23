import Lean.Data.Json
import EvmYul.FFI.ffi
import Ratsol.Spec.Sha256

/-!
# What `solc`'s output gives besides the interface

`Ratsol.Solc.StandardJson` reads a contract's interface from `solc`'s standard JSON output. To
verify the contract and report what was verified, three more of its outputs are needed:

- `irOptimized`, the optimized Yul IR: the text the theorem is about, and the Yul `solc` assembles
  into the bytecode.
- `evm.bytecode.object` and `evm.deployedBytecode.object`: the creation and runtime bytecode, in
  hexadecimal. The report gives their keccak256 hashes; the runtime one is the code hash of the
  deployed contract.
- `metadata`: a JSON document, in a string, in which `solc` records its own version and the settings
  it compiled with.

Read from one output, all of them come from one compilation, which is what binds the verified Yul to
the reported bytecode.
-/

namespace Ratsol.Solc

open Lean (Json)

/-- The compiler version and the settings that decide the code, as `solc` records them. -/
structure Compiler where
  /-- The long version, such as `0.8.39+commit.ce47f2c8`. -/
  version : String
  viaIR : Bool
  evmVersion : String
  optimizerEnabled : Bool
  optimizerRuns : Nat
  deriving DecidableEq, Repr

/-- The compiled forms of a contract. -/
structure Artifacts where
  /-- `irOptimized`, as `solc` printed it. -/
  irOptimized : String
  /-- The creation bytecode. -/
  creation : ByteArray
  /-- The runtime bytecode. -/
  runtime : ByteArray

/-- The value of a hexadecimal digit. -/
def hexDigit? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes written in hexadecimal by `s`, two digits per byte, without a `0x` prefix. -/
def bytesOfHex? (s : String) : Option ByteArray :=
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | hi :: lo :: rest, acc => do
      let b := 16 * (← hexDigit? hi) + (← hexDigit? lo)
      go rest (acc.push b.toUInt8)
    | [_], _ => none
  go s.toList .empty

/-- keccak256 of `b`, in lowercase hexadecimal. Computed by the C implementation the Yul semantics
    uses; this is a hash for the report, never part of a proof. -/
def keccak256Hex (b : ByteArray) : String := Ratsol.Spec.Sha256.hex (ffi.KEC b)

private def withContext {α : Type} (ctx : String) (x : Except String α) : Except String α :=
  x.mapError (s!"{ctx}: " ++ ·)

private def getStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?

/-- The entry of contract `name` of `source` in the output. -/
def contractEntry (out : Json) (source name : String) : Except String Json :=
  withContext s!"{source}:{name}" do
    (← (← out.getObjVal? "contracts").getObjVal? source).getObjVal? name

/-- The bytecode `solc` gave under `evm.<key>.object`. -/
def readBytecode (c : Json) (key : String) : Except String ByteArray :=
  withContext s!"evm.{key}.object" do
    let s ← getStr (← (← c.getObjVal? "evm").getObjVal? key) "object"
    if s.isEmpty then throw "empty"
    match bytesOfHex? s with
    | some b => pure b
    | none => throw "not hexadecimal"

/-- Whether the bytecode calls a library: until it is linked, the library's address is written
    `__$<hash>$__`, which is not hexadecimal. -/
def refersToLibrary (c : Json) : Bool :=
  ["bytecode", "deployedBytecode"].any fun key =>
    let object : Except String String := do getStr (← (← c.getObjVal? "evm").getObjVal? key) "object"
    match object with
    | .ok s => (s.splitOn "__$").length > 1
    | .error _ => false

/-- The compiled forms of a contract, from its entry in the output. -/
def readArtifacts (c : Json) : Except String Artifacts := do
  let irOptimized ← withContext "irOptimized" (getStr c "irOptimized")
  if irOptimized.isEmpty then throw "irOptimized: empty"
  return { irOptimized, creation := ← readBytecode c "bytecode",
           runtime := ← readBytecode c "deployedBytecode" }

/-- The compiler and its settings, from the metadata in a contract's entry. -/
def readCompiler (c : Json) : Except String Compiler := withContext "metadata" do
  let metadata ← Json.parse (← getStr c "metadata")
  let version ← getStr (← metadata.getObjVal? "compiler") "version"
  let settings ← metadata.getObjVal? "settings"
  -- `solc` leaves `viaIR` out of the metadata when it is off
  let viaIR ← match settings.getObjVal? "viaIR" with
    | .ok v => v.getBool?
    | .error _ => pure false
  let optimizer ← settings.getObjVal? "optimizer"
  return { version, viaIR, evmVersion := ← getStr settings "evmVersion",
           optimizerEnabled := ← (← optimizer.getObjVal? "enabled").getBool?,
           optimizerRuns := ← (← optimizer.getObjVal? "runs").getNat? }

end Ratsol.Solc
