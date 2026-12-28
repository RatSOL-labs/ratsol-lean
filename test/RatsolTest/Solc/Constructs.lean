import Ratsol.Solc.Constructs
import Lean.Data.Json.Elab

/-!
# Finding constructs in `solc`'s AST

Small AST fragments in the shape `solc` writes, run by `#guard`. The contracts of `test/Constructs`
check the same on `solc`'s own output (`scripts/check_constructs.py`).
-/

namespace RatsolTest.Solc.Constructs

open Lean (Json)
open Ratsol.Solc

def typed (type : String) : Json := json% {nodeType: "Identifier", name: "x",
  typeDescriptions: {typeIdentifier: $type}}

/-- A call of a function of the given kind, `line` lines down in `a.sol`. -/
def call (kind : String) (line : Nat := 1) (arguments : List Json := []) : Json :=
  let src := s!"{line - 1}:1:0"
  let callee := typed s!"t_function_{kind}_nonpayable$__$returns$__$"
  let arguments := Json.arr arguments.toArray
  json% {nodeType: "FunctionCall", src: $src, expression: $callee, arguments: $arguments}

def member (type name : String) : Json :=
  let object := typed type
  json% {nodeType: "MemberAccess", src: "0:1:0", memberName: $name, expression: $object}

/-- A reference to the declaration `id`, as in a call of a function or a modifier. -/
def ref (id : Nat) : Json := json% {nodeType: "Identifier", name: "f", referencedDeclaration: $id}

def node (type : String) (line : Nat := 1) (body : List Json := []) : Json :=
  let src := s!"{line - 1}:1:0"
  let body := Json.arr body.toArray
  json% {nodeType: $type, src: $src, body: $body}

/-- A function named `f<id>`, on line `id`. -/
def function (id : Nat) (body : List Json) (visibility := "internal")
    (type := "FunctionDefinition") : Json :=
  let name := s!"f{id}"
  let src := s!"{id - 1}:1:0"
  let body := Json.arr body.toArray
  json% {nodeType: $type, id: $id, name: $name, visibility: $visibility, src: $src, body: $body}

/-- A contract definition. Its id is made from the name's first letter, 1000 for `A`, 1001 for `B`, and
    so on; `bases` are the names of those it inherits from, in the order of its linearization. -/
def definition (name kind : String) (members : List Json) (bases : List String := []) : Json :=
  let members := Json.arr members.toArray
  let id (name : String) : Nat := 1000 + name.front.toNat - 'A'.toNat
  let own := id name
  let order := Lean.toJson ((name :: bases).map id)
  json% {nodeType: "ContractDefinition", id: $own, name: $name, contractKind: $kind,
    linearizedBaseContracts: $order, nodes: $members}

/-- What is found for contract `C` of `a.sol` in the given nodes of `a.sol` and `b.sol`. Both files
    have nine empty lines. -/
def found (a : List Json) (b : List Json := []) : List Construct :=
  let a := Json.arr a.toArray
  let b := Json.arr b.toArray
  let out := json% {sources: {"a.sol": {id: 0, ast: {nodes: $a}}, "b.sol": {id: 1, ast: {nodes: $b}}}}
  let text := (String.ofList (List.replicate 9 '\n')).toUTF8
  constructs out "a.sol" "C" (Sources.read out [("a.sol", text), ("b.sol", text)])

/-- The same for the body of one external function, as a reason names it. -/
def names (body : List Json) : List String :=
  (found [definition "C" "contract" [function 1 body "external"]]).map (·.found.render)

-- every kind of call and every member of the tables is found, with its Yul
#guard Constructs.callKinds.all fun (kind, name, yul) =>
  (found [definition "C" "contract" [function 1 [call kind 4] "external"]]).map
    (fun c => (c.found, c.yul)) == [(⟨name, " (a.sol:4)"⟩, yul)]
#guard Constructs.members.all fun (type, m, name, yul) =>
  (found [definition "C" "contract" [function 1 [member type m] "external"]]).map
    (fun c => (c.found, c.yul)) == [(⟨name, " (a.sol:1)"⟩, yul)]
#guard Constructs.loops.all fun (type, name) =>
  (found [definition "C" "contract" [function 1 [node type 3] "external"]]).map
    (fun c => (c.found, c.yul)) == [(⟨name, " (a.sol:3)"⟩, [forLoop])]

-- calls and members of the same name that are something else
#guard names [call "internal", call "objectcreation", call "keccak256", member "t_magic_message" "sender",
  member "t_struct$_S_$1_storage" "timestamp", typed "t_uint256"] == []

-- `this` is no construct to report: the theorems are about any address of the contract
#guard names [json% {nodeType: "Identifier", name: "this", src: "0:1:0",
  typeDescriptions: {typeIdentifier: "t_contract$_C_$9"}}] == []

-- the call of a `try` is not named again, but what is in its arguments and clauses is
#guard
  let try_ : Json := json% {nodeType: "TryStatement", src: "1:1:0",
    externalCall: $(call "external" 2 [call "gasleft" 3]), clauses: [$(call "sha256" 4)]}
  names [try_] == ["`try`/`catch` (a.sol:2)", "`gasleft()` (a.sol:3)", "`sha256` (a.sol:4)"]

-- in the order of the text, each once for every line
#guard names [call "send" 5, call "send" 2, call "transfer" 3, call "send" 5]
  == ["`send` (a.sol:2)", "`transfer` (a.sol:3)", "`send` (a.sol:5)"]

/-! ## Inline assembly -/

def yulCall (name : String) : Json :=
  json% {nodeType: "YulFunctionCall", src: "0:1:0", functionName: {name: $name}}

def yulFunction (name : String) (body : List Json) : Json :=
  let body := Json.arr body.toArray
  json% {nodeType: "YulFunctionDefinition", src: "2:1:0", name: $name, body: $body}

def assembly (statements : List Json) : Json :=
  let statements := Json.arr statements.toArray
  json% {nodeType: "InlineAssembly", AST: {nodeType: "YulBlock", statements: $statements}}

#guard names [yulCall "timestamp"] == ["`timestamp` in assembly (a.sol:1)"]
#guard names [assembly [yulFunction "f" [yulCall "f"]]]
  == ["`f` in assembly (a.sol:1)", "the recursive assembly function `f` (a.sol:3)"]
#guard names [assembly [yulFunction "f" [yulCall "g"]]] == ["`g` in assembly (a.sol:1)"]
-- through another function
#guard names [assembly [yulFunction "f" [yulCall "g"], yulFunction "g" [yulCall "f"]]]
  == ["`g` in assembly (a.sol:1)", "`f` in assembly (a.sol:1)",
    "the recursive assembly function `f` (a.sol:3)", "the recursive assembly function `g` (a.sol:3)"]

/-! ## The code that can run -/

/-- A loop on the given line, in `a.sol` or, for `file` 1, `b.sol`. -/
def loop (line : Nat) (file : Nat := 0) : Json :=
  let src := s!"{line - 1}:1:{file}"
  json% {nodeType: "ForStatement", src: $src}

-- an internal function or a modifier counts only if something that runs refers to it
#guard (found [definition "C" "contract" [function 1 [ref 2] "external", function 2 [ref 3],
    function 3 [loop 3] (type := "ModifierDefinition"), function 4 [loop 4]]]).map (·.found.render)
  == ["a `for` loop (a.sol:3)"]
-- the initial value of a state variable runs
#guard (found [definition "C" "contract" [json% {nodeType: "VariableDeclaration", id: 1,
    value: $(call "gasleft" 2)}]]).map (·.found.render) == ["`gasleft()` (a.sol:2)"]
-- libraries and free functions count, in any source, and so does a user-defined operator
#guard (found [definition "C" "contract" [function 1 [ref 2, json% {nodeType: "BinaryOperation",
    function: 3}] "external"]]
    [definition "L" "library" [function 2 [loop 2 1], function 4 [loop 4 1]], function 3 [loop 3 1]]).map
      (·.found.render) == ["a `for` loop (b.sol:2)", "a `for` loop (b.sol:3)"]
-- so do constants, of libraries and outside contracts
#guard
  let constant (id line : Nat) : Json := json% {nodeType: "VariableDeclaration", id: $id,
    value: $(call "sha256" line)}
  (found [constant 2 2, constant 5 5, definition "L" "library" [constant 3 3],
    definition "C" "contract" [function 1 [ref 2, ref 3] "external"]]).map (·.found.render)
      == ["`sha256` (a.sol:2)", "`sha256` (a.sol:3)"]
-- the value of a constant of the contract runs where the constant is used, and in its getter
#guard
  let constant (id : Nat) (visibility : String) : Json := json% {nodeType: "VariableDeclaration",
    id: $id, mutability: "constant", visibility: $visibility, value: $(call "sha256" id)}
  (found [definition "C" "contract" [constant 2 "private", constant 3 "private", constant 4 "private",
    constant 5 "public", function 1 [ref 2] "external",
    (function 6 [ref 3] "public").setObjVal! "kind" "constructor"]]).map
      (fun c => (c.found.place, c.creation, c.runtime))
  == [(" (a.sol:2)", false, true), (" (a.sol:3)", true, false), (" (a.sol:5)", false, true)]
-- what the constructor and what the other functions run is told apart
#guard (found [definition "C" "contract" [function 1 [loop 1, ref 3] "external",
    (function 2 [loop 2, ref 3] "public").setObjVal! "kind" "constructor", function 3 [loop 3]]]).map
      (fun c => (c.found.place, c.creation, c.runtime))
  == [(" (a.sol:1)", false, true), (" (a.sol:2)", true, false), (" (a.sol:3)", true, true)]
-- a variable whose initial value calls a function that reads it is no recursion
#guard (found [definition "C" "contract" [json% {nodeType: "VariableDeclaration", id: 1,
    value: $(ref 2)}, function 2 [ref 1]]]).isEmpty
-- another contract's function runs in that contract
#guard (found [definition "C" "contract" [function 1 [ref 2] "external"],
  definition "D" "contract" [function 2 [loop 2] "external"]]).isEmpty

/-! ## Inheritance -/

/-- A function named `f` with the given id, on line `id`. -/
def f (id : Nat) (body : List Json) (visibility := "internal") : Json :=
  (function id body visibility).setObjVal! "name" "f"

/-- A call of `f` as a member of something of the given type. -/
def memberRef (type : String) (id : Nat) : Json :=
  (member type "f").setObjVal! "referencedDeclaration" id

-- what a base contract declares runs in the contract, but not a function that is overridden
#guard (found [definition "B" "contract" [function 1 [loop 1] "public", f 2 [loop 2] "public"],
    definition "C" "contract" [f 3 [] "public"] ["B"]]).map (·.found.render)
  == ["a `for` loop (a.sol:1)"]
-- a name alone calls the function that overrides the one it refers to
#guard (found [definition "B" "contract" [function 1 [ref 2] "public", f 2 [loop 2]],
    definition "C" "contract" [f 3 [loop 3]] ["B"]]).map (·.found.render) == ["a `for` loop (a.sol:3)"]
-- `super.f` calls the next one in the order of the contract, here that of `B` from `D`, though it
-- refers to that of `A`; a private function overrides nothing
#guard (found [definition "A" "contract" [f 1 [loop 1]], definition "B" "contract" [f 2 [loop 2]] ["A"],
    definition "D" "contract" [f 3 [memberRef "t_type$_t_super$_D_$1003_$" 1]] ["A"],
    definition "C" "contract" [function 4 [ref 3] "public", f 5 [loop 5] "private"]
      ["D", "B", "A"]]).map (·.found.render) == ["a `for` loop (a.sol:2)"]
-- `A.f` calls the one it names, and calling an overridden function is no recursion
#guard (found [definition "A" "contract" [f 1 [loop 1] "public"],
    definition "C" "contract" [f 2 [memberRef "t_type$_t_contract$_A_$1000_$" 1] "public"] ["A"]]).map
      (·.found.render) == ["a `for` loop (a.sol:1)"]

-- the constructor, `receive` and `fallback` have no name, and none of them overrides another
#guard
  let unnamed (id : Nat) (kind : String) :=
    ((function id [loop id] "external").setObjVal! "name" "").setObjVal! "kind" kind
  (found [definition "C" "contract" [unnamed 1 "constructor", unnamed 2 "receive",
    unnamed 3 "fallback"]]).map (fun c => (c.found.place, c.creation, c.runtime))
  == [(" (a.sol:1)", true, false), (" (a.sol:2)", false, true), (" (a.sol:3)", false, true)]
-- `receive` overrides that of a base contract
#guard
  let receive (id : Nat) :=
    ((function id [loop id] "external").setObjVal! "name" "").setObjVal! "kind" "receive"
  (found [definition "B" "contract" [receive 1], definition "C" "contract" [receive 2] ["B"]]).map
    (·.found.render) == ["a `for` loop (a.sol:2)"]
-- the creation code computes what a contract gives the constructor of a base contract
#guard
  let base := json% {nodeType: "InheritanceSpecifier", arguments: [$(ref 2)]}
  (found [definition "B" "contract" [], (definition "C" "contract" [function 2 [loop 2]] ["B"]).setObjVal!
    "baseContracts" (Json.arr #[base])]).map (fun c => (c.found.place, c.creation, c.runtime))
  == [(" (a.sol:2)", true, false)]

-- recursion, direct and through another function; `f4` only calls a recursive function
#guard names [ref 1] == ["the recursive function `f1` (a.sol:1)"]
#guard (found [definition "C" "contract" [function 4 [ref 2] "external", function 2 [ref 3],
    function 3 [ref 2]]]).map (fun c => (c.found.render, c.yul))
  == [("the recursive function `f2` (a.sol:2)", [recursion]),
    ("the recursive function `f3` (a.sol:3)", [recursion])]

-- nothing is found in an output without the contract
#guard (constructs (json% {}) "a.sol" "C").isEmpty

end RatsolTest.Solc.Constructs
