import Ratsol.Solc.Headers
import Ratsol.Verify.Input

/-!
# From `solc`'s output to a skeleton specification

`skeletonOf` writes the skeleton (`Ratsol.Spec.Skeleton`) for one contract of `solc`'s standard JSON
output. The contract is read as for a verification (`Ratsol.Verify.Input`), so one that could not
be verified because of its compiler, its declarations or its layout stops with the same status and
reason. Its Yul is not read.

The skeleton is checked against the contract's interface before it is returned, so it always names
every function exactly once with the right parameter types. The check does not compare the return
types, which come from the AST. It fails for a contract a specification cannot be written for yet,
such as one with a `$` in the name of a function.
-/

namespace Ratsol.Verify

open Lean (Json)
open Ratsol.Solc Ratsol.Spec

/-- The skeleton for contract `name` of `solc`'s output `outText`, or the result it stops with.
    `texts` are the texts of the source files, by name, for the lines in reasons. -/
def skeletonOf (outText name : String) (texts : List (String × ByteArray) := []) :
    Except Result String := do
  let (r, c) ← readCompiled { status := .error, reason := none } outText name texts
  let (_, iface) ← readInterface r c
  let headers ← orStop r .error "solc's output" (readHeaders c.out c.source name)
  let vars := iface.vars.map (·.name) ++ iface.immutables.map (·.name)
  let text := skeleton c.source name vars headers iface.unselected
  let _ ← orStop r .unsupported
    "a specification cannot be written for this contract yet; its skeleton does not check"
    (checkText iface text)
  return text

/-- What `ratsol-core spec-new` writes: `text`, the skeleton, or `null` and why there is none
    (`status` and `reason`, as in the result of a verification). -/
def skeletonJson : Except Result String → Json
  | .ok text => Json.mkObj [("text", text), ("status", Json.null), ("reason", Json.null)]
  | .error r => Json.mkObj [("text", Json.null), ("status", r.status.name),
      ("reason", r.reason.getD "")]

end Ratsol.Verify
