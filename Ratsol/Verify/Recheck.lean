import Ratsol.Axioms

/-!
# What the generated file proved, checked without the solver's library

`lean` loads cvc5's native code to check the generated file, and that code can do anything in the
process: declare another theorem under the expected name, or print any message. `leanchecker`
replays the declarations of the resulting `.olean` through the kernel in another process, but does
not know which theorem is expected, does not look at axioms, and passes over `unsafe` and `partial`
declarations.

`compare` closes that gap. It reads two modules: the one that was proved, and the one with the same
statements and no proofs, which `lean` wrote without the library (`Ratsol.Verify.statementSource`).
It accepts the first if

- both import the same modules, and the first declares nothing that these declare already;
- it has each expected theorem, as a theorem, with the same type;
- each definition of the module that the type depends on is the same in both;
- everything the theorem and its proof depend on is safe, and the axioms among it are in
  `Ratsol.allowedAxioms`.

Of the first module only the imports and the constants are read, never the entries of environment
extensions, which can hold code that Lean runs on import. That the proofs are right is left to
`leanchecker`, which must read the same file.

This protects against a wrong result of the process that loaded the library. It does not protect
against code that changes Lean, Ratsol or `ratsol-core` on disk.
-/

namespace Ratsol.Verify.Recheck

open Lean

/-- The constants a module declares, by name. -/
abbrev Constants := Std.HashMap Name ConstantInfo

/-- The imports and the constants of the module in `file`. -/
unsafe def readModule (file : System.FilePath) : IO (Array Import × Constants) := do
  let (data, _) ← readModuleData file
  if data.isModule then throw <| .userError "the file is in the module system"
  let constants : Constants := data.constants.foldl (init := {}) fun m c => m.insert c.name c
  if constants.size != data.constants.size || data.constNames != data.constants.map (·.name) then
    throw <| .userError "the file's list of names is not that of its constants"
  return (data.imports, constants)

/-- `start` and every constant it depends on, by `find`. The value of `start` itself, a theorem's
    proof, counts only if `proof` is set. -/
def dependencies (find : Name → Option ConstantInfo) (start : Name) (proof : Bool) :
    Except String (Array ConstantInfo) := do
  let mut seen : NameHashSet := {}
  let mut todo := #[start]
  let mut found := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := find name | throw s!"there is no constant {name}"
    found := found.push c
    todo := todo ++ c.type.getUsedConstants
    if proof || name != start then
      if let some value := c.value? (allowOpaque := true) then
        todo := todo ++ value.getUsedConstants
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
  return found

/-- Two theorems with the same statement, or the same definition twice. -/
def sameConstant (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type &&
    match a, b with
    | .thmInfo _, .thmInfo _ => true
    | .defnInfo x, .defnInfo y => x.value == y.value && x.safety == y.safety
    | _, _ => false

/-- Why the module in `proved` does not prove `theorems` as the one in `expected` states them; `none`
    if it does. -/
unsafe def compare (proved expected : System.FilePath) (theorems : List Name) :
    IO (Option String) := do
  let (provedImports, provedConstants) ← readModule proved
  let (imports, constants) ← readModule expected
  if provedImports != imports then return some "it imports other modules"
  let env ← importModules imports {} (loadExts := false)
  for name in provedConstants.keys do
    if env.contains name then return some s!"it declares {name} again"
  let findIn (own : Constants) (name : Name) := own[name]? <|> env.find? name
  for name in theorems do
    let some thm := provedConstants[name]? | return some s!"it does not declare {name}"
    unless thm matches .thmInfo _ do return some s!"{name} is not a theorem"
    for c in ← IO.ofExcept (dependencies (findIn constants) name false) do
      if constants.contains c.name then
        let some own := provedConstants[c.name]? | return some s!"it does not declare {c.name}"
        unless sameConstant own c do return some s!"{c.name} is not the expected one"
    for c in ← IO.ofExcept (dependencies (findIn provedConstants) name true) do
      if c.isUnsafe || c.isPartial then return some s!"{name} depends on {c.name}, which is unsafe"
      if c matches .axiomInfo _ then
        unless Ratsol.allowedAxioms.contains c.name do
          return some s!"{name} depends on the axiom {c.name}"
  return none

/-- `ratsol-core recheck <proved.olean> <expected.olean> <theorem>...`, which `ratsol-core verify` runs
    as a process of its own: exits with 0 if `compare` accepts the first file, and prints why not
    otherwise. -/
unsafe def main (args : List String) : IO UInt32 := do
  let proved :: expected :: theorem₁ :: theorems := args
    | IO.eprintln "usage: ratsol-core recheck <proved.olean> <expected.olean> <theorem>..."; return 2
  try
    initSearchPath (← findSysroot)
    match ← compare proved expected ((theorem₁ :: theorems).map String.toName) with
    | none => return 0
    | some reason => IO.println reason; return 1
  catch e => IO.println s!"{e}"; return 1

end Ratsol.Verify.Recheck
