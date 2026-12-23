import Ratsol.Verify.Result
import Lean.Data.Json.Elab

/-!
# The JSON form of a verification result

The fields of `schema/verify-result.v0.schema.json`, and the reading of the objects `vc_meets`
logs, run by `#guard`. A result of every status is written by `ratsol verify` in ratsol-cli's tests.
-/

namespace RatsolTest.Verify.Result

open Lean (Json)
open Ratsol.Verify Ratsol.Solc

/-- The keys of an object, in the order `Json` keeps them. -/
def keys (j : Json) : List String :=
  match j with
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []

-- every field of the schema, nothing else, even when almost nothing is known
#guard keys (Result.toJson { status := .error, reason := some "no" }) ==
  ["compiler", "contract", "functions", "hashes", "reason", "schemaVersion", "status", "theorem",
   "trusted"]

#guard (Result.toJson { status := .error, reason := some "no" }).compress ==
  "{\"compiler\":null,\"contract\":null,\"functions\":[],\"hashes\":{\"creationBytecode\":null," ++
  "\"runtimeBytecode\":null,\"specification\":null,\"yul\":null},\"reason\":\"no\"," ++
  "\"schemaVersion\":0,\"status\":\"ERROR\",\"theorem\":null,\"trusted\":" ++
  (Json.arr (trusted.map Json.str).toArray).compress ++ "}"

def proved : Result where
  status := .proved
  reason := none
  contract := some ("src/Owner.sol", "Owner")
  compiler := some { version := "0.8.39+commit.ce47f2c8", viaIR := true, evmVersion := "cancun",
                     optimizerEnabled := true, optimizerRuns := 200 }
  hashes := { specification := "aa", yul := "bb", creationBytecode := "cc", runtimeBytecode := "dd" }
  theoremResult := some { name := "T", statement := "S", axioms := ["propext"] }
  functions := [{ signature := "owner()", status := "proved" }]

#guard (Result.toJson proved).getObjValD "contract" == json% {source: "src/Owner.sol", name: "Owner"}
#guard (Result.toJson proved).getObjValD "compiler" ==
  json% {version: "0.8.39+commit.ce47f2c8", viaIR: true, evmVersion: "cancun",
    optimizer: {enabled: true, runs: 200}}
#guard (Result.toJson proved).getObjValD "hashes" ==
  json% {specification: {sha256: "aa"}, yul: {sha256: "bb"}, creationBytecode: {keccak256: "cc"},
    runtimeBytecode: {keccak256: "dd"}}
#guard (Result.toJson proved).getObjValD "theorem" ==
  json% {name: "T", statement: "S", axioms: ["propext"]}
#guard (Result.toJson proved).getObjValD "functions" ==
  json% [{signature: "owner()", status: "proved", "open": [], error: null}]
#guard (Result.toJson proved).getObjValD "reason" == Json.null
#guard (Result.toJson proved).getObjValD "status" == "PROVED"

-- the objects `vc_meets` logs, read back
#guard (FunctionResult.fromJson? (json% {ratsol: "function", signature: "owner()",
    status: "proved", "open": [], error: null})).toOption ==
  some ({ signature := "owner()", status := "proved" } : FunctionResult)
#guard (FunctionResult.fromJson? (json% {ratsol: "function", signature: "setOwner(address)",
    status: "open", "open": [{requirement: "r", goals: ["g1", "g2"]}], error: null})).toOption ==
  some ({ signature := "setOwner(address)", status := "open",
          opens := [{ requirement := "r", goals := ["g1", "g2"] }] } : FunctionResult)
#guard (FunctionResult.fromJson? (json% {ratsol: "function", signature: "f()", status: "open",
    "open": [], error: "boom"})).toOption ==
  some ({ signature := "f()", status := "open", error := some "boom" } : FunctionResult)
#guard (FunctionResult.fromJson? (json% {signature: "f()"})).toOption.isNone

end RatsolTest.Verify.Result
