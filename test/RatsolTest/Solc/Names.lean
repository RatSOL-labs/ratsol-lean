import Ratsol.Solc.Names
import Lean.Data.Json.Elab

/-!
# Finding the variables whose name means something else in the contract

Small ASTs in the shape `solc` writes, run by `#guard`: `C` inherits from `Base`, which has a variable `cap`.
-/

namespace RatsolTest.Solc.Names

open Lean (Json)
open Ratsol.Solc

/-- A state variable, immutable or constant. -/
def stateVar (id : Nat) (name : String) (visibility := "private") (mutability := "mutable") : Json :=
  json% {nodeType: "VariableDeclaration", id: $id, name: $name, visibility: $visibility, mutability: $mutability,
    typeName: {nodeType: "ElementaryTypeName", typeDescriptions: {typeString: "uint256"}}}

def constant (id : Nat) (name : String) (visibility := "internal") : Json := stateVar id name visibility "constant"

/-- Another declaration, such as an enum, or a contract without members. -/
def declaration (type : String) (id : Nat) (name : String) (kind := "") : Json :=
  json% {nodeType: $type, id: $id, name: $name, contractKind: $kind, nodes: []}

/-- A contract with the ids `lineage`, its own first. -/
def contract (name : String) (lineage : List Nat) (members : List Json) : Json :=
  let id := lineage.headD 0
  let members := Json.arr members.toArray
  json% {nodeType: "ContractDefinition", id: $id, name: $name, contractKind: "contract",
    linearizedBaseContracts: $lineage, nodes: $members}

/-- A file with the declarations `nodes`, where `names` have the meanings `exported`. -/
def file (nodes : List Json) (exported : List (String × List Nat) := []) : Json :=
  let nodes := Json.arr nodes.toArray
  let exported := Json.mkObj (exported.map fun (x, ids) => (x, Lean.toJson ids))
  json% {ast: {nodeType: "SourceUnit", exportedSymbols: $exported, nodes: $nodes}}

def base (members : List Json := [stateVar 10 "cap"]) : Json := contract "Base" [1] members

/-- The variables found for `C`: the contract that declares each, the one that reads the name, what it means
    there, and whether only as `x.y`. -/
def found (files : List Json) : Option (List (String × String × String × Bool)) := do
  let out := Json.mkObj [("sources", Json.mkObj (files.zipIdx.map fun (f, i) => (s!"{i}.sol", f)))]
  let c ← (Names.units out).flatMap (fun u => ((u.getObjVal? "nodes" >>= Json.getArr?).toOption.getD #[]).toList)
    |>.find? fun n => (n.getObjValAs? String "name").toOption == some "C"
  let source := files.findIdx fun f => ((f.getObjVal? "ast" >>= (·.getObjVal? "nodes") >>= Json.getArr?).toOption.getD #[]).contains c
  let hidden ← (lineage out s!"{source}.sol" "C" >>= hiddenVariables out).toOption
  return hidden.map fun h => (h.owner.name, h.reader, h.other.render, h.qualifier)

def inC (kind : String) (qualifier := false) : Option (List (String × String × String × Bool)) :=
  some [("Base", "C", s!"the {kind} `cap`", qualifier)]

-- a constant of the contract, whatever its visibility, and for an immutable of the base contract too
#guard ["private", "internal", "public"].all fun v =>
  found [file [base, contract "C" [2, 1] [constant 20 "cap" v]]] == inC "constant"
#guard found [file [base [stateVar 10 "cap" "private" "immutable"], contract "C" [2, 1] [constant 20 "cap"]]] ==
  inC "constant"
-- inherited, and `private` in another base contract
#guard found [file [base, contract "D" [3] [constant 30 "cap"], contract "C" [2, 3, 1] []]] ==
  some [("Base", "C", "the constant `cap`", false), ("Base", "D", "the constant `cap`", false)]
#guard found [file [base, contract "D" [3] [constant 30 "cap" "private"], contract "C" [2, 3, 1] []]] ==
  some [("Base", "D", "the constant `cap`", false)]
-- of the file, also under another name, and only if the file sees it
#guard found [file [constant 40 "cap", base, contract "C" [2, 1] []] [("cap", [40])]] == inC "constant"
#guard found [file [constant 40 "limit"], file [base, contract "C" [2, 1] []] [("cap", [40])]] ==
  some [("Base", "C", "the constant `limit`, imported as `cap`", false)]
#guard found [file [constant 40 "cap"] [("cap", [40])], file [base, contract "C" [2, 1] []]] == some []
-- of the file of another base contract
#guard found [file [constant 40 "cap", contract "D" [3] []] [("cap", [40])], file [base, contract "C" [2, 3, 1] []]] ==
  some [("Base", "D", "the constant `cap`", false)]
-- what has values only as `cap.x`
#guard found [file [declaration "ContractDefinition" 40 "cap" "library", base, contract "C" [2, 1] []] [("cap", [40])]] ==
  inC "library" true
#guard found [file [base, contract "C" [2, 1] [declaration "EnumDefinition" 20 "cap"]]] == inC "enum" true

-- the contract's own variable is what its name means, whatever a base contract or the file calls so
#guard found [file [constant 40 "cap", contract "Base" [1] [constant 10 "cap" "private"],
  contract "C" [2, 1] [stateVar 20 "cap"]] [("cap", [40])]] == some []
-- so is one that the contract inherits and can name
#guard found [file [constant 40 "cap", base [stateVar 10 "cap" "internal"], contract "C" [2, 1] []] [("cap", [40])]] ==
  some []
-- nothing else has the name, or only a function, whose name alone is not a value
#guard found [file [base, contract "C" [2, 1] [constant 20 "limit"]]] == some []
#guard found [file [base, contract "C" [2, 1] [declaration "FunctionDefinition" 20 "cap"]]] == some []
-- which hides a constant of the file
#guard found [file [constant 40 "cap", base, contract "C" [2, 1] [declaration "FunctionDefinition" 20 "cap"]]
  [("cap", [40])]] == some []

end RatsolTest.Solc.Names
