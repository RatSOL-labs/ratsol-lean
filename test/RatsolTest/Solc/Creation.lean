import Ratsol.Solc.Creation
import Lean.Data.Json.Elab

/-!
# Finding the inline assembly that a deployment can run

Small AST fragments in the shape `solc` writes, run by `#guard`. The contracts of `test/Constructs`
check the same on `solc`'s own output (`scripts/check_constructs.py`).
-/

namespace RatsolTest.Solc.Creation

open Lean (Json)
open Ratsol.Solc

/-- A block of inline assembly that calls `builtin`, at the byte `id`. -/
def assembly (id : Nat) (builtin := "add") : Json :=
  let src := s!"{id}:1:0"
  json% {nodeType: "InlineAssembly", id: $id, src: $src,
    AST: {nodeType: "YulFunctionCall", src: $src, functionName: {nodeType: "YulIdentifier", name: $builtin}}}

/-- A reference to the declaration `id`. -/
def ref (id : Nat) : Json := json% {nodeType: "Identifier", name: "f", referencedDeclaration: $id}

/-- A function or modifier that holds `body`. -/
def function (id : Nat) (name : String) (body : List Json) (kind := "function")
    (type := "FunctionDefinition") : Json :=
  let body := Json.arr body.toArray
  json% {nodeType: $type, id: $id, name: $name, kind: $kind, visibility: "internal", body: $body}

def constructor (id : Nat) (body : List Json) : Json := function id "" body "constructor"

def stateVariable (id : Nat) (value : Json) (mutability := "mutable") : Json :=
  json% {nodeType: "VariableDeclaration", id: $id, name: "v", mutability: $mutability, value: $value}

/-- A contract, or a library, whose base contracts get `arguments`. -/
def definition (id : Nat) (members : List Json) (arguments : List Json := []) (kind := "contract") : Json :=
  let members := Json.arr members.toArray
  let arguments := Json.arr arguments.toArray
  json% {nodeType: "ContractDefinition", id: $id, contractKind: $kind, nodes: $members,
    baseContracts: [{nodeType: "InheritanceSpecifier", arguments: $arguments}]}

/-- The ids of the blocks found for a contract with the lineage `chain`, next to the nodes `others`. -/
def found (chain : List Json) (others : List Json := []) : List Nat :=
  let nodes := Json.arr (chain ++ others).toArray
  let out := json% {sources: {"a.sol": {id: 0, ast: {nodes: $nodes}}}}
  (creationAssembly out chain (Sources.read out)).filterMap fun b => (b.getObjValAs? Nat "id").toOption

-- the constructor, and not a function that it does not refer to
#guard found [definition 100 [constructor 1 [assembly 10], function 2 "f" [assembly 20]]] == [10]
#guard found [definition 100 [constructor 1 [ref 2], function 2 "f" [ref 3], function 3 "g" [assembly 20]]] == [20]
-- once, and in the order of the source
#guard found [definition 100 [constructor 1 [ref 2, ref 2, assembly 30], function 2 "f" [assembly 20]]] == [20, 30]
-- initial values, but a constant's only if something refers to it
#guard found [definition 100 [stateVariable 1 (ref 2), function 2 "f" [assembly 20]]] == [20]
#guard found [definition 100 [stateVariable 1 (ref 2) "immutable", function 2 "f" [assembly 20]]] == [20]
#guard found [definition 100 [stateVariable 1 (ref 2) "constant", function 2 "f" [assembly 20]]] == []
#guard found [definition 100 [constructor 3 [ref 1], stateVariable 1 (ref 2) "constant", function 2 "f" [assembly 20]]] == [20]
-- modifiers
#guard found [definition 100 [constructor 1 [ref 2], function 2 "m" [assembly 20] (type := "ModifierDefinition")]] == [20]
-- what a base contract runs, and the arguments its constructor gets, from any contract of the lineage
#guard found [definition 100 [], definition 101 [constructor 1 [assembly 10]]] == [10]
#guard found [definition 100 [] [ref 2]] [function 2 "f" [assembly 20]] == [20]
#guard found [definition 100 [], definition 101 [] [ref 2]] [function 2 "f" [assembly 20]] == [20]
-- libraries and free functions, but not other contracts
#guard found [definition 100 [constructor 1 [ref 2]]] [definition 102 [function 2 "f" [assembly 20]] (kind := "library")]
  == [20]
#guard found [definition 100 [constructor 1 []]] [definition 102 [constructor 2 [assembly 20]]] == []
-- an operator that the user defines
#guard found [definition 100 [constructor 1 [json% {nodeType: "BinaryOperation", function: 2}]]]
  [function 2 "add" [assembly 20]] == [20]
-- a function stands for each one with its name in the lineage, but not for one elsewhere
#guard found [definition 100 [function 2 "f" [assembly 20]], definition 101 [constructor 1 [ref 3], function 3 "f" []]]
  == [20]
#guard found [definition 100 [constructor 1 [ref 3], function 2 "f" [assembly 20], function 3 "f" []]] == [20]
#guard found [definition 100 [constructor 1 [ref 3], function 3 "f" []]] [function 2 "f" [assembly 20]] == []
-- two that call each other
#guard found [definition 100 [constructor 1 [ref 2], function 2 "f" [ref 3], function 3 "g" [ref 2, assembly 30]]] == [30]

#guard (builtinCallsIn ["codesize", "codecopy"] (assembly 10 "codesize")).map (·.name) == ["codesize"]
#guard (builtinCallsIn ["codesize", "codecopy"] (assembly 10 "mload")).isEmpty

end RatsolTest.Solc.Creation
