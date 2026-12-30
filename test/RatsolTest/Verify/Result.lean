import Ratsol.Verify.Result
import Lean.Data.Json.Elab

/-!
# The JSON form of a verification result

The fields of `schema/verify-result.v1.schema.json`, and the reading of the objects `vc_meets` and
`vc_deployment` log, run by `#guard`. A result of every status is written by `ratsol verify` in ratsol-cli's tests.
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
  ["compiler", "contract", "deployment", "functions", "hashes", "reason", "schemaVersion", "status", "theorem",
   "trusted"]

#guard (Result.toJson { status := .error, reason := some "no" }).compress ==
  "{\"compiler\":null,\"contract\":null,\"deployment\":null,\"functions\":[],\"hashes\":{\"creationBytecode\":null," ++
  "\"runtimeBytecode\":null,\"specification\":null,\"yul\":null},\"reason\":\"no\"," ++
  "\"schemaVersion\":1,\"status\":\"ERROR\",\"theorem\":null,\"trusted\":" ++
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
  json% [{signature: "owner()", status: "proved", "open": [], error: null, counterexample: null}]
#guard (Result.toJson proved).getObjValD "reason" == Json.null
#guard (Result.toJson proved).getObjValD "status" == "PROVED"

#guard (Result.toJson proved).getObjValD "deployment" == Json.null
#guard (Result.toJson proved).getObjValD "trusted" == Json.arr (trusted.map Json.str).toArray

/-- With an invariant, a second theorem, and more to rely on. -/
def deployed : Result :=
  { proved with
    deployment := some { status := "proved",
                         theoremResult := some { name := "D", statement := "S", axioms := [] } } }

#guard (Result.toJson deployed).getObjValD "deployment" ==
  json% {status: "proved", "open": [], error: null, "theorem": {name: "D", statement: "S", "axioms": []}}
#guard (Result.toJson deployed).getObjValD "trusted" ==
  Json.arr ((trusted ++ trustedDeployment).map Json.str).toArray

#guard DeploymentResult.toJson
    { status := "open", opens := [{ requirement := "r", goals := ["g"] }], error := some "e" } ==
  json% {status: "open", "open": [{requirement: "r", goals: ["g"]}], error: "e", "theorem": null}

/-- A counterexample to OwnerBuggy's `setOwner`. -/
def ownerCounterexample : Counterexample where
  requirement := "when reverts_if holds, the call must revert"
  violation := "reverts_if holds, but the call did not revert"
  caller := 0xab
  value := 0
  args := [("newOwner", .address, 0xab)]
  storage := [{ slot := 0, word := 1 }, { slot := 0, key := some 0xab, word := 2 ^ 256 - 1 }]
  witnesses := [2 ^ 160]

def disproved : Result :=
  { proved with
    status := .disproved
    reason := some "a counterexample"
    theoremResult := none
    functions := [{ signature := "setOwner(address)", status := "open",
                    counterexample := some ownerCounterexample }] }

#guard (Result.toJson disproved).getObjValD "status" == "DISPROVED"
#guard (Result.toJson disproved).getObjValD "functions" ==
  json% [{signature: "setOwner(address)", status: "open", "open": [], error: null,
    counterexample: {requirement: "when reverts_if holds, the call must revert",
      violation: "reverts_if holds, but the call did not revert",
      caller: "0x00000000000000000000000000000000000000ab", value: "0",
      args: [{name: "newOwner", type: "address",
        value: "0x00000000000000000000000000000000000000ab"}],
      storage: [{slot: "0", word: "1"},
        {mapping: "0", key: "171",
         word: "115792089237316195423570985008687907853269984665640564039457584007913129639935"}],
      witnesses: ["1461501637330902918203684832716283019655932542976"], revertData: null,
      ghosts: [], calldata: null}}]
-- a word after the first of a struct in a mapping says how far after it
#guard StorageWord.toJson { slot := 2, key := some 7, offset := 1, word := 5 } ==
  json% {mapping: "2", key: "7", offset: "1", word: "5"}

-- a DISPROVED result lists what the counterexample relies on
#guard (Result.toJson disproved).getObjValD "trusted" ==
  Json.arr (trustedDisproved.map Json.str).toArray

-- every result says that the constructor is trusted to deploy the code the result is about
#guard [proved, deployed, disproved].all fun r => r.trusted.contains returnsRuntimeCode

-- values by type, and revert data
#guard valueText .bool 1 == "true" && valueText .bool 0 == "false"
#guard valueText (.uint 8) 255 == "255"
#guard valueText (.fixedBytes 4) 0xabcdef == "0x00abcdef" && valueText (.fixedBytes 1) 0 == "0x00"
-- a signed integer with its sign, at both ends of its type
#guard valueText (.int 256) (2 ^ 256 - 1) == "-1" && valueText (.int 256) 1 == "1"
#guard valueText (.int 24) (2 ^ 23) == "-8388608" && valueText (.int 24) (2 ^ 23 - 1) == "8388607"
#guard (Counterexample.toJson { ownerCounterexample with revertData := some "0x4e487b71" }
  |>.getObjValD "revertData") == "0x4e487b71"

-- ghost variables by name, in decimal, negative ones too
#guard (Counterexample.toJson { ownerCounterexample with ghosts := [("deposited", 3), ("debt", -1)] }
  |>.getObjValD "ghosts") ==
  json% [{name: "deposited", value: "3"}, {name: "debt", value: "-1"}]

-- the calldata of a call to `receive` or `fallback`
#guard (Counterexample.toJson { ownerCounterexample with calldata := some "0x" }
  |>.getObjValD "calldata") == "0x"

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

-- the object `vc_deployment` logs
#guard (DeploymentResult.fromJson? (json% {ratsol: "deployment", status: "open",
    "open": [{requirement: "r", goals: ["g"]}], error: null})).toOption ==
  some { status := "open", opens := [{ requirement := "r", goals := ["g"] }] }

-- with the solver's reasons, one per goal (`null` for a goal it was not tried on); they are only
-- read, not written back
#guard (FunctionResult.fromJson? (json% {ratsol: "function", signature: "f()", status: "open",
    "open": [{requirement: "r", goals: ["g1", "g2"], solver: ["model", null]}], error: null})).toOption ==
  some ({ signature := "f()", status := "open",
          opens := [{ requirement := "r", goals := ["g1", "g2"], solver := [some "model", none] }] } :
    FunctionResult)
#guard OpenHalf.toJson { requirement := "r", goals := ["g"], solver := [some "model"] } ==
  json% {requirement: "r", goals: ["g"]}

end RatsolTest.Verify.Result
