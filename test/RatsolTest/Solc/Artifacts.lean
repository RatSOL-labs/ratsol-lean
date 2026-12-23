import Ratsol.Solc.Artifacts
import Ratsol.Solc.Bytecode
import Lean.Data.Json.Elab

/-!
# Reading the Yul, the bytecode and the metadata from `solc`'s output

Small hand-written contract entries in the shape `solc` writes, run by `#guard`. The keccak256
hashes need the native implementation, so they are checked end to end by `ratsol verify` instead.
-/

namespace RatsolTest.Solc.Artifacts

open Lean (Json)
open Ratsol.Solc

-- hexadecimal: two digits per byte, either case, nothing else
#guard bytesOfHex? "" == some .empty
#guard (bytesOfHex? "00ff10").map (·.toList) == some [0, 255, 16]
#guard (bytesOfHex? "AbCd").map (·.toList) == some [0xab, 0xcd]
#guard bytesOfHex? "0" == none
#guard bytesOfHex? "0x00" == none
#guard bytesOfHex? "zz" == none

def entry (ir creation runtime : String) : Json :=
  json% {irOptimized: $ir, evm: {bytecode: {object: $creation},
    deployedBytecode: {object: $runtime}}}

#guard match readArtifacts (entry "object \"C\" {}" "6080" "60") with
  | .ok a => a.irOptimized == "object \"C\" {}" && a.creation.toList == [0x60, 0x80] &&
    a.runtime.toList == [0x60]
  | .error _ => false

def artifactsError? (j : Json) : Option String :=
  match readArtifacts j with
  | .ok _ => none
  | .error e => some e

#guard artifactsError? (entry "" "6080" "60") == some "irOptimized: empty"
#guard artifactsError? (entry "x" "" "60") == some "evm.bytecode.object: empty"
#guard artifactsError? (entry "x" "6080" "60zz") == some "evm.deployedBytecode.object: not hexadecimal"
#guard refersToLibrary (entry "x" "6080" "73__$0123$__60")
#guard !refersToLibrary (entry "x" "6080" "60")
#guard artifactsError? (json% {evm: {}}) == some "irOptimized: property not found: irOptimized"

/-- A contract entry whose metadata has `settings`. -/
def withMetadata (settings : Json) : Json :=
  let metadata := json% {compiler: {version: "0.8.39+commit.ce47f2c8"}, settings: $settings}
  json% {metadata: $(metadata.compress)}

#guard (readCompiler (withMetadata (json% {evmVersion: "cancun", viaIR: true,
    optimizer: {enabled: true, runs: 200}}))).toOption ==
  some ({ version := "0.8.39+commit.ce47f2c8", viaIR := true, evmVersion := "cancun",
           optimizerEnabled := true, optimizerRuns := 200 } : Compiler)

-- `solc` leaves `viaIR` out when it is off
#guard (readCompiler (withMetadata (json% {evmVersion: "osaka",
    optimizer: {enabled: false, runs: 200}}))).toOption ==
  some ({ version := "0.8.39+commit.ce47f2c8", viaIR := false, evmVersion := "osaka",
           optimizerEnabled := false, optimizerRuns := 200 } : Compiler)

#guard (readCompiler (json% {metadata: "not json"})).toOption.isNone

/-! `solcBytecode`, which `solc_bytecode%` runs, finds the contract in any source file. -/

def output : String :=
  (json% {contracts: {"a.sol": {A: {}}, "b.sol": {C: {evm: {bytecode: {object: "6001fe"},
    deployedBytecode: {object: ""}}}}}}).compress

#guard (solcBytecode output "C" "bytecode").toOption == some ⟨#[0x60, 0x01, 0xfe]⟩
#guard (solcBytecode output "C" "deployedBytecode").toOption.isNone
#guard (solcBytecode output "D" "bytecode").toOption.isNone

#guard (solc_bytecode% output "C" "bytecode" : ByteArray) == ⟨#[0x60, 0x01, 0xfe]⟩

/-- error: solc_bytecode%: no contract D -/
#guard_msgs in
example : ByteArray := solc_bytecode% output "D" "bytecode"

end RatsolTest.Solc.Artifacts
