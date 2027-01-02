import Lean.Data.Json

/-!
# The `solc` releases `ratsol verify` supports

`solc-versions.json` lists them: for each, its version, the long version it writes into the metadata, the
EVM version contracts must be compiled for, and the SHA-256 of its official binaries. ratsol-cli has a
copy of this file, from which it takes the hashes.

Each release has one EVM version. The semantics models Cancun, which `solc` knows since 0.8.24. Before
that it is Shanghai: what Cancun changed for code compiled for Shanghai is `selfdestruct`, which is not
supported.

This is a library of its own because it reads the list when it is compiled (`lakefile.lean`).
-/

namespace SolcVersions

open Lean (Json)

/-- A supported release of `solc`. -/
structure Release where
  /-- Such as `0.8.39`. -/
  version : String
  /-- Such as `0.8.39+commit.ce47f2c8`, as the metadata records it. -/
  longVersion : String
  /-- The EVM version a contract must be compiled for with this release. -/
  evmVersion : String
  deriving DecidableEq, Repr

/-- The releases listed in `text`, oldest first. -/
def read (text : String) : Except String (List Release) := do
  (← (← Json.parse text).getArr?).toList.mapM fun j => do
    let string (key : String) : Except String String := do (← j.getObjVal? key).getStr?
    return { version := ← string "version", longVersion := ← string "longVersion",
             evmVersion := ← string "evmVersion" }

/-- The supported releases, oldest first. If the list could not be read there would be none, and every
    contract would be refused. -/
def supported : List Release := (read (include_str "solc-versions.json")).toOption.getD []

end SolcVersions
