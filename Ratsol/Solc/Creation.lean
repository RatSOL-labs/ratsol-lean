import Ratsol.Solc.Constructs

/-!
# The source code that a deployment can run

`creationCode` gives the parts of the source that the creation code of a contract can run, and
`creationAssembly` the inline assembly in them. A check that refuses a contract for what its
constructor does looks here, so nothing that can run may be missing.

`Ratsol.Solc.constructs` answers a question close to this one, to name what a contract uses. It works out which
function a call of a virtual function runs, from the names of types, and two different types can have the same
name. Here a reference to a function or modifier of the contract stands for each one with its name, in the
contract and those it inherits from: overridden ones and overloads too. So this can find code that does not
run.
-/

namespace Ratsol.Solc

open Lean (Json)

namespace Constructs

/-- The functions and modifiers of a contract with the lineage `chain` that a reference to `id` may run:
    those with the same name as `id`, or `id` alone if it is not one of them. -/
def sameName (chain : List Json) (id : Nat) : List Nat :=
  let members := (chain.flatMap (arr · "nodes")).filter fun n =>
    ["FunctionDefinition", "ModifierDefinition"].contains ((str? n "nodeType").getD "")
  match members.find? (nat? · "id" == some id) with
  | none => [id]
  | some m => (members.filter (str? · "name" == str? m "name")).filterMap (nat? · "id")

end Constructs

open Constructs in
/-- The parts of the source that the creation code of a contract with the given `lineage` can run: the
    constructors and the initial values of the state variables, its own and inherited, the arguments it gives
    the constructors it inherits, and every function, modifier and constant these refer to, directly or
    through others. A pointer to a function counts as a call. -/
def creationCode (out : Json) (chain : List Json) : List Json :=
  let defs := definitions out chain
  let next (j : Json) : List Nat :=
    -- with an empty dispatch, `references` gives the declarations as the AST has them
    ((references [] j).flatMap (sameName chain)).filter fun i => defs.any (·.1 == i)
  let roots := chain.flatMap fun c =>
    (arr c "nodes").filter startsCreation ++ (arr c "baseContracts").flatMap (arr · "arguments")
  let called := reachable (fun i => ((defs.lookup i).map next).getD []) (roots.flatMap next)
  roots ++ called.filterMap (defs.lookup ·)

/-- The nodes in the order of the source files and of the text. -/
private def inOrder (sources : Sources) (nodes : List Json) : List Json :=
  let position (j : Json) : Nat × Nat := ((sources.locate j).map fun l => (l.file.id, l.offset)).getD (0, 0)
  (nodes.map fun j => (position j, j)).mergeSort (fun (a, _) (b, _) => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2))
    |>.map (·.2)

/-- The blocks of inline assembly in that code (`creationCode`), each once, in the order of the source. -/
def creationAssembly (out : Json) (chain : List Json) (sources : Sources := []) : List Json :=
  inOrder sources <| ((creationCode out chain).flatMap (nodesOfType "InlineAssembly")).foldl (init := [])
    fun acc b => if acc.any (Constructs.nat? · "id" == Constructs.nat? b "id") then acc else acc ++ [b]

/-- The calls of the builtins `names` in a block of inline assembly, in the order of the source. -/
def builtinCallsIn (names : List String) (block : Json) (sources : Sources := []) : List Found :=
  (inOrder sources (nodesOfType "YulFunctionCall" block)).filterMap fun j => do
    let f ← (j.getObjVal? "functionName" >>= (·.getObjValAs? String "name")).toOption
    guard (names.contains f)
    return ⟨f, sources.at j⟩

end Ratsol.Solc
