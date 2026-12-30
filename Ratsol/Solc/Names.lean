import Ratsol.Solc.StandardJson

/-!
# State variables whose name means something else in the contract

A specification names every state variable and immutable of the contract, those of its base contracts
included, even a `private` one, which the contract itself cannot name. In the contract the same name may
then mean another declaration, such as a constant: whoever reads the specification next to the source
takes it for that one. `hiddenVariables` finds these.
-/

namespace Ratsol.Solc

open Lean (Json)
open Ratsol.Layout

/-- A `private` state variable or immutable of a base contract, and what its name means elsewhere. -/
structure HiddenVariable where
  decl : Decl
  /-- The contract that declares it, and the place there. -/
  owner : Found
  /-- The contract where the name means `other`: the contract itself, or one it inherits from. -/
  reader : String
  /-- What the name means there, with its place. -/
  other : Found
  /-- Whether `other` has values only as `x.y`: a library, contract, enum or imported file. -/
  qualifier : Bool
  deriving DecidableEq, Repr

namespace Names

private def str (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

private def list (j : Json) (k : String) : List Json :=
  ((j.getObjVal? k >>= Json.getArr?).toOption.map (·.toList)).getD []

private def id? (j : Json) : Option Nat := (j.getObjValAs? Nat "id").toOption

/-- The source units of the output. -/
def units (out : Json) : List Json :=
  match out.getObjVal? "sources" with
  | .ok (.obj members) => members.toList.filterMap fun (_, j) => (j.getObjVal? "ast").toOption
  | _ => []

/-- What `name` means at the level of the file `unit`: declared there, or imported, perhaps with another
name (`exportedSymbols`). -/
def inFile (all : List Json) (unit : Json) (name : String) : List Json :=
  let ids := ((unit.getObjVal? "exportedSymbols" >>= (·.getObjValAs? (List Nat) name)).toOption).getD []
  (all.flatMap (list · "nodes")).filter fun n => (id? n).any ids.contains

/-- What `name` means in the code of the contract that `chain` starts with: a member of it, or one it inherits
that is not `private`, and otherwise a declaration of its file. -/
def meaning (all : List Json) (chain : List Json) (name : String) : List Json :=
  let own := (chain.head?.map (list · "nodes")).getD []
  let inherited := (chain.tail.flatMap (list · "nodes")).filter (str · "visibility" != "private")
  match (own ++ inherited).filter (str · "name" == name) with
  | [] =>
    let unit := all.find? fun u => (list u "nodes").any fun n => (id? n).isSome && id? n == chain.head?.bind id?
    (unit.map (inFile all · name)).getD []
  | found => found

/-- What a declaration that has a value, or qualifies one, is called, and whether it only qualifies one. A
function is not among them: its name alone is not a value. -/
def valueKind (j : Json) : Option (String × Bool) :=
  match str j "nodeType" with
  | "VariableDeclaration" =>
    let kind := match str j "mutability" with
      | "mutable" => "state variable"
      | kind => kind
    some (kind, false)
  | "ContractDefinition" => some (str j "contractKind", true)
  | "EnumDefinition" => some ("enum", true)
  | "ImportDirective" => some ("imported file", true)
  | _ => none

end Names

open Names in
/-- The variables of the base contracts that a contract with the given `lineage` cannot name, and whose name
means something else in it, or a constant in another contract it inherits from. -/
def hiddenVariables (out : Json) (chain : List Json) (sources : Sources := []) :
    Except String (List HiddenVariable) := do
  let all := units out
  let structs ← readStructs out sources
  let contracts := all.flatMap (list · "nodes")
  let chainOf (c : Json) : List Json :=
    (((c.getObjValAs? (List Nat) "linearizedBaseContracts").toOption).getD []).filterMap fun i =>
      contracts.find? (id? · == some i)
  let c :: bases := chain | throw "no contract"
  bases.flatMapM fun base => do
    let hidden := (list base "nodes").filter fun n =>
      str n "nodeType" == "VariableDeclaration" && str n "visibility" == "private" && str n "mutability" != "constant"
    hidden.flatMapM fun v => do
      let name := str v "name"
      let inContract := (meaning all chain name).map (c, ·)
      -- another base contract that reads a constant by this name
      let inBases := (bases.filter (id? · != id? base)).flatMap fun b =>
        ((meaning all (chainOf b) name).filter (str · "mutability" == "constant")).map (b, ·)
      let found := (inContract ++ inBases).filterMap fun (reader, d) =>
        (valueKind d).map fun (kind, qualifier) => (str reader "name", kind, qualifier, d)
      if found.isEmpty then return []
      let type ← typeOfTypeName (← v.getObjVal? "typeName") sources structs
      return found.map fun (reader, kind, qualifier, d) =>
        { decl := ⟨name, type⟩, owner := ⟨str base "name", sources.at v⟩, reader, qualifier
          -- an imported declaration may have another name in its own file
          other := ⟨s!"the {kind} `{if str d "name" == "" then name else str d "name"}`",
            sources.at d ++ if str d "name" ∈ ["", name] then "" else s!", imported as `{name}`"⟩ }

end Ratsol.Solc
