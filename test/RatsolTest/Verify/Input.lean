import Ratsol.Verify.Input
import Lean.Data.Json.Elab

/-!
# What `prepare` stops on before hashing

Hand-written outputs in the shape `solc` writes, run by `#guard`: each one stops with `ERROR`
before the bytecode is hashed (keccak256 needs the native implementation). The later steps, and the
other statuses, are checked end to end by `ratsol verify` in ratsol-cli's tests.
-/

namespace RatsolTest.Verify.Input

open Lean (Json)
open Ratsol.Abi Ratsol.Spec Ratsol.Verify

/-- The status and reason `prepare` stops with, or `none` if it does not stop. -/
def stopsWith (out : String) (name := "C") : Option (String × String) :=
  match prepare out name "contract C {}" with
  | .ok _ => none
  | .error r => some (r.status.name, r.reason.getD "")

/-- A contract entry with the given compiler settings in its metadata. -/
def entry (version := "0.8.39+commit.ce47f2c8") (viaIR := true) (evm := "cancun") : Json :=
  let metadata := json% {compiler: {version: $version},
    settings: {viaIR: $viaIR, evmVersion: $evm, optimizer: {enabled: true, runs: 200}}}
  json% {metadata: $(metadata.compress)}

/-- An output with contracts `C` in `a.sol` and the given others. -/
def output (c : Json) (others : List (String × String) := []) (errors : Json := json% []) :
    String :=
  let extra := others.map fun (s, n) => (s, Json.mkObj [(n, c)])
  (Json.mkObj [("errors", errors),
    ("contracts", Json.mkObj ([("a.sol", Json.mkObj [("C", c)])] ++ extra))]).compress

#guard (stopsWith "{").map (·.1) == some "ERROR"
#guard (stopsWith "{").map (·.2.startsWith "solc's output is not JSON") == some true

#guard stopsWith (output (entry) (errors := json% [{severity: "error",
    formattedMessage: "ParserError: x"}])) == some ("ERROR", "solc reported errors:\nParserError: x")

-- a warning is not an error: reading goes on, here to the missing contract
#guard stopsWith (output (entry) (errors := json% [{severity: "warning",
    formattedMessage: "Warning: x"}])) (name := "D") ==
  some ("ERROR", "solc's output has no contract named D (it has: a.sol:C)")

#guard stopsWith (output (entry) [("b.sol", "C")]) ==
  some ("ERROR", "several contracts are named C, in a.sol, b.sol")

/-- Whether `prepare` accepts the compiler: it then stops later, since these outputs have no Yul. -/
def acceptsCompiler (version evm : String) : Bool :=
  (stopsWith (output (entry (version := version) (evm := evm)))).any (·.2.startsWith "solc's output: irOptimized")

-- every release from 0.8.20 to 0.8.39, each for its own EVM version only
#guard SolcVersions.supported.map (·.version) == (List.range 20).map (s!"0.8.{· + 20}")
#guard SolcVersions.supported.all fun v =>
  let other := if v.evmVersion == "cancun" then "shanghai" else "cancun"
  v.longVersion.startsWith s!"{v.version}+commit." && acceptsCompiler v.longVersion v.evmVersion &&
    !acceptsCompiler v.longVersion other
#guard SolcVersions.supported.filterMap (fun v => if v.evmVersion == "shanghai" then some v.version else none) ==
  ["0.8.20", "0.8.21", "0.8.22", "0.8.23"]

-- older and newer releases, and another build of a supported version
#guard ["0.8.19+commit.7dd6d404", "0.9.0+commit.e1c1dafd", "0.8.26+commit.00000000"].all fun v =>
  stopsWith (output (entry (version := v))) == some ("ERROR", s!"the contract was compiled by solc {v}; \
    ratsol verify supports only the releases of solc 0.8.20 to 0.8.39")

#guard (stopsWith (output (entry (viaIR := false)))).map (·.2.startsWith
  "the contract was not compiled via IR") == some true

#guard stopsWith (output (entry (evm := "osaka"))) ==
  some ("ERROR", "the contract was compiled for the EVM version osaka; with solc 0.8.39, ratsol verify \
    supports only cancun")
#guard stopsWith (output (entry (version := "0.8.20+commit.a1b79de6"))) ==
  some ("ERROR", "the contract was compiled for the EVM version cancun; with solc 0.8.20, ratsol verify \
    supports only shanghai")

-- the specification's hash is known from the start, and the contract once it is found
#guard match prepare (output (entry (evm := "osaka"))) "C" "x" with
  | .error r => r.hashes.specification == some (Ratsol.Spec.specHash "x") &&
    r.contract == some ("a.sol", "C") && r.compiler.isSome
  | .ok _ => false

/-- Why `check` refuses the one contract in `solc`'s output `text`, if it does. -/
def refusedBy {α : Type} (check : Ratsol.Solc.Contract → Except String α) (text : String) : Option String :=
  match Ratsol.Solc.readContracts text with
  | .ok [c] => match check c with
    | .ok _ => none
    | .error e => some e
  | _ => some "not one contract"

-- which of `receive` and `fallback` a contract has
#guard refusedBy unselected (include_str "../Receiver/Receiver.json") == none
#guard match Ratsol.Solc.readContracts (include_str "../Receiver/Receiver.json") with
  | .ok [c] => (unselected c).toOption == some [.receive, .fallback]
  | _ => false
-- a `fallback` that takes the calldata, and a function with the name of one of the two, are refused
#guard refusedBy (fun c => unselected { c with unselected := [⟨"fallback(bytes)", " (a.sol:5)"⟩] })
    (include_str "../Owner/Owner.json") ==
  some "it has a `fallback` function (a.sol:5) that takes the calldata as a parameter, which a \
    specification cannot describe"
#guard refusedBy (fun c => unselected { c with
    unselected := [⟨"receive", " (a.sol:5)"⟩]
    decls := { c.decls with functions := c.decls.functions ++ [{ name := "receive", params := [] }] } })
    (include_str "../Owner/Owner.json") ==
  some "it has a `receive` function (a.sol:5) and a function named receive(), which a specification \
    cannot tell apart"

-- a contract that reads calldata itself is refused; `solc`'s own reads for the parameters do not count
#guard refusedBy checkCalldata (include_str "../Owner/Owner.json") == none
#guard refusedBy (fun c => checkCalldata { c with calldataReads := [⟨"msg.data", " (a.sol:3)"⟩, ⟨"calldatasize", ""⟩] })
    (include_str "../Owner/Owner.json") ==
  some "its source, or a library or free function compiled with it, reads calldata directly \
    (msg.data (a.sol:3), calldatasize), and a specification says nothing about calldata with more than a \
    function's arguments"

-- so is one that sets a calldata variable in assembly
#guard refusedBy (fun c => checkCalldata { c with
    calldataWrites := [⟨"a.offset", " (a.sol:3)"⟩, ⟨"a.length", " (a.sol:4)"⟩] })
    (include_str "../Owner/Owner.json") ==
  some "its source, or a library or free function compiled with it, sets a calldata variable in inline \
    assembly (a.offset (a.sol:3), a.length (a.sol:4)), and could then read calldata after a function's \
    arguments, which a specification says nothing about"
-- and one with a function pointer that takes a calldata struct, if it has assembly
#guard refusedBy (fun c => checkCalldata { c with calldataPointers := [⟨"g", " (a.sol:3)"⟩] })
  (include_str "../Owner/Owner.json") == none
#guard refusedBy (fun c => checkCalldata { c with
    calldataPointers := [⟨"g", " (a.sol:3)"⟩], assembly := [⟨"inline assembly", " (a.sol:5)"⟩] })
    (include_str "../Owner/Owner.json") ==
  some "its source, or a library or free function compiled with it, has inline assembly (a.sol:5) and a \
    pointer to a function with a calldata parameter or return value (g (a.sol:3)). Inline assembly can \
    change what such a pointer calls, and the function could then read calldata that is not a valid argument"

/-- Why `checkReads` refuses Owner with this runtime code, with inline assembly in the source or without. -/
def readsRefused (code : String) (assembly : Bool) : Option String :=
  match Ratsol.Yul.readObject ("object \"C\" { code { } object \"C_deployed\" { code { " ++ code ++ " } } }") >>=
      Ratsol.Yul.Cst.Object.deployed with
  | .error e => some e
  | .ok runtime => refusedBy (fun c => checkReads
      { c with assembly := if assembly then [⟨"inline assembly", " (a.sol:5)"⟩] else [] }
      [("setOwner(address)", 0x13af4035), ("owner()", 0x8da5cb5b)] runtime.code)
    (include_str "../Owner/Owner.json")

-- the Yul is looked at only if the source has inline assembly, with the arguments of each function
#guard readsRefused "sstore(0, calldataload(mload(0)))" (assembly := false) == none
#guard readsRefused "sstore(0, calldataload(mload(0)))" (assembly := true) ==
  some "the code of owner() reads calldata at a position that is not known, and a specification \
    says nothing about calldata with more than a function's arguments. Inline assembly can cause this: \
    inline assembly (a.sol:5)"
#guard readsRefused "sstore(0, calldataload(4))" (assembly := true) ==
  some "the code of owner() reads calldata at byte 4, after its arguments, and a specification says \
    nothing about calldata with more than a function's arguments. Inline assembly can cause this: \
    inline assembly (a.sol:5)"
#guard readsRefused "switch shr(224, calldataload(0)) case 0x13af4035 { sstore(0, calldataload(4)) }"
  (assembly := true) == none

/-! ## What a constructor can read -/

/-- A block of inline assembly that calls `builtin`. -/
def assembly (builtin : String) : Json := json% {nodeType: "InlineAssembly",
  AST: {nodeType: "YulFunctionCall", functionName: {nodeType: "YulIdentifier", name: $builtin}}}

/-- Why `checkInitcode` refuses creation code `code` with this inline assembly in what it can run. -/
def initcodeRefused (params : Except String (List SolType)) (assembly : List Json) (code : String) :
    Option String :=
  match Ratsol.Yul.readObject ("object \"C\" { code { " ++ code ++ " } }") with
  | .error e => some e
  | .ok creation => match checkInitcode params assembly creation.code with
    | .ok _ => none
    | .error e => some e

/-- The end of each reason. -/
def unsaid : String := ", and the theorem about the deployment, which an invariant needs, says nothing \
  about bytes sent after the constructor's arguments"

/-- What `solc` writes for the runtime code, and before it for a constructor with parameters. -/
def runtimeCopy : String := "codecopy(128, 200, 300) return(128, 300) "
def argumentsCopy : String := "codecopy(128, 500, sub(codesize(), 500)) "

-- `solc`'s own reads
#guard initcodeRefused (.ok []) [] runtimeCopy == none
#guard initcodeRefused (.ok [.uint 256]) [] (argumentsCopy ++ runtimeCopy) == none
-- the optimizer may repeat `codesize`
#guard initcodeRefused (.ok [.uint 256]) [] (argumentsCopy ++ runtimeCopy ++ "sstore(0, codesize())") == none
-- in assembly, with and without parameters
#guard initcodeRefused (.ok []) [assembly "codesize"] runtimeCopy ==
  some ("its constructor, or code that it can run, reads the creation code in inline assembly (codesize)" ++ unsaid)
#guard initcodeRefused (.ok [.bool]) [assembly "codecopy"] runtimeCopy ==
  some ("its constructor, or code that it can run, reads the creation code in inline assembly (codecopy)" ++ unsaid)
-- twice at the same place, named once
#guard initcodeRefused (.ok []) [assembly "codesize", assembly "codesize"] runtimeCopy ==
  initcodeRefused (.ok []) [assembly "codesize"] runtimeCopy
-- any other assembly is refused only with parameters, which may be outside the subset
#guard initcodeRefused (.ok []) [assembly "mload"] runtimeCopy == none
#guard [.ok [.uint 256], .error "a string"].all fun params =>
  initcodeRefused params [assembly "add"] runtimeCopy ==
    some ("its constructor has parameters and can run inline assembly. `solc` copies everything sent after \
      the creation code to memory, where inline assembly can read it" ++ unsaid)
-- in the Yul, if the source does not show it
#guard [([], "sstore(0, codesize())"), ([], "codecopy(0, 600, 32)"), ([.uint 256], argumentsCopy ++ "codecopy(0, 600, 32)")].all
  fun (params, code) => initcodeRefused (.ok params) [] (code ++ runtimeCopy) ==
    some ("its creation code reads itself for more than the runtime code and the constructor's arguments" ++ unsaid)

/-! ## What a constructor can deploy -/

/-- Why `checkReturn` refuses creation code `code`, for the runtime object `D`, with this inline assembly in
    what it can run. `inSource` says whether there is assembly anywhere. -/
def returnRefused (assembly : List Json) (code : String) (inSource := true) : Option String :=
  match Ratsol.Yul.readObject ("object \"C\" { code { " ++ code ++ " } object \"D\" { code { stop() } } }") with
  | .error e => some e
  | .ok creation => match checkReturn assembly inSource creation with
    | .ok _ => none
    | .error e => some e

-- as `solc` writes it, with and without the optimizer
#guard ["{ let s := datasize(\"D\") codecopy(128, dataoffset(\"D\"), s) return(128, s) }",
  "sstore(0, 1) let p := mload(64) codecopy(p, dataoffset(\"D\"), datasize(\"D\")) \
    setimmutable(p, \"7\", mload(128)) setimmutable(p, \"9\", mload(160)) return(p, datasize(\"D\")) \
    function f() { revert(0, 0) }",
  -- a constructor that always reverts
  "{ revert(0, 0) }"].all fun code => returnRefused [assembly "sstore"] code == none

/-- What `solc` writes at the end. -/
def ending : String := " let p := mload(64) codecopy(p, dataoffset(\"D\"), datasize(\"D\")) return(p, datasize(\"D\"))"

-- `return` and `stop` in assembly
#guard ["return", "stop"].all fun builtin => returnRefused [assembly "add", assembly builtin] ending ==
  some s!"its constructor, or code that it can run, ends the deployment in inline assembly ({builtin}). The \
    contract could then have other code than the runtime code `solc` writes, which a result is about"
-- in the Yul, if the source does not show it
#guard ["if callvalue() { return(0, 2) }" ++ ending, "if callvalue() { stop() }" ++ ending,
  "f()" ++ ending ++ " function f() { return(0, 2) }", "return(0, 2)", "stop()",
  -- another place, size or object, or something between the copy and the `return`
  "codecopy(128, dataoffset(\"D\"), datasize(\"D\")) return(0, datasize(\"D\"))",
  "codecopy(128, dataoffset(\"D\"), 2) return(128, datasize(\"D\"))",
  "codecopy(128, dataoffset(\"D\"), datasize(\"D\")) return(128, 2)",
  "codecopy(128, dataoffset(\"C\"), datasize(\"C\")) return(128, datasize(\"C\"))",
  "codecopy(mload(64), dataoffset(\"D\"), datasize(\"D\")) return(mload(64), datasize(\"D\"))",
  "codecopy(128, dataoffset(\"D\"), datasize(\"D\")) mstore(128, 0) return(128, datasize(\"D\"))",
  "let s := datasize(\"D\") if callvalue() { s := 2 } codecopy(128, dataoffset(\"D\"), s) return(128, s)"].all
  fun code => returnRefused [] code ==
    some "its creation code does not end as `solc` writes it, by returning the runtime code, which a result is \
      about. Inline assembly can cause this"
-- without assembly in the source, all of it is `solc`'s
#guard returnRefused [] "stop()" (inSource := false) == none

/-! ## The structs a specification names -/

/-- `C.Range` and `Lib.Range` have members of the same types, in another order. -/
def structs : Interface :=
  { contract := "C", vars := [], unselected := []
    selectors := [("f((uint128,uint128))", 1), ("g()", 2)]
    structs := [⟨"C.Range", [⟨"low", .uint 128⟩, ⟨"high", .uint 128⟩]⟩,
      ⟨"Lib.Range", [⟨"high", .uint 128⟩, ⟨"low", .uint 128⟩]⟩] }

/-- Why the specification of `f` and `g` is refused, for a contract where both have a `C.Range`. -/
def structsRefused (param returned : String) : Option String :=
  let headers := [⟨"f", [(.struct "C.Range", "r")], .nothing⟩, ⟨"g", [], .one (.struct "C.Range")⟩]
  let spec := s!"spec C \{ function f({param} r) \{ }\nfunction g() returns ({returned}) \{ } }"
  match checkText structs spec, checkStructs structs headers spec with
  | .error e, _ => some s!"does not check: {e}"
  | _, .error e => some e
  | _, _ => none

#guard structsRefused "C.Range" "C.Range" == none
#guard structsRefused "Lib.Range" "C.Range" ==
  some "line 1, column 10: a parameter of f is the struct C.Range, not Lib.Range"
#guard structsRefused "C.Range" "Lib.Range" ==
  some "line 2, column 1: a return value of g is the struct C.Range, not Lib.Range"

/-! ## Names that mean something else in the contract -/

/-- `Base` has a `private` variable `cap`, a `private` struct `limits` and a `private` immutable `keeper`. -/
def withHidden : Interface :=
  { contract := "C", unselected := [], structs := [⟨"Limits", [⟨"max", .uint 256⟩]⟩]
    vars := [⟨"cap", .uint 256⟩, ⟨"limits", .struct "Limits"⟩, ⟨"minted", .uint 256⟩,
      ⟨"balances", .mapping .address (.uint 256)⟩]
    immutables := [⟨"keeper", .address, 7⟩]
    selectors := [("mint(uint256)", 1)] }

/-- In `C`, `cap` and `keeper` are constants and `limits` is a library. -/
def hidden : List Ratsol.Solc.HiddenVariable :=
  let owner := ⟨"Base", " (a.sol:3)"⟩
  [⟨⟨"cap", .uint 256⟩, owner, "C", ⟨"the constant `cap`", " (a.sol:6)"⟩, false⟩,
    ⟨⟨"keeper", .address⟩, owner, "C", ⟨"the constant `keeper`", " (a.sol:7)"⟩, false⟩,
    ⟨⟨"limits", .struct "Limits"⟩, owner, "C", ⟨"the library `limits`", " (b.sol:1)"⟩, true⟩]

/-- Why the specification of `mint` with these clauses is refused, after `before`. -/
def namesRefused (clauses : String) (before := "") (hidden := hidden) : Option String :=
  let spec := s!"spec C \{ {before}\nfunction mint(uint256 n) \{ {clauses} } }"
  match checkText withHidden spec, checkNames withHidden.structs hidden spec with
  | .error e, _ => some s!"does not check: {e}"
  | _, .error e => some e
  | _, _ => none

#guard namesRefused "reverts_if n > cap;" ==
  some "line 2, column 28: 'cap' would be read from the private variable `cap` of Base (a.sol:3), but in C \
    `cap` is the constant `cap` (a.sol:6). Rename one of them in the contract or, to mean a constant, write \
    its value"
#guard namesRefused "reverts_if n > limits.max;" ==
  some "line 2, column 28: 'limits.max' would be read from the private variable `limits` of Base (a.sol:3), \
    but in C `limits` is the library `limits` (b.sol:1). Rename one of them in the contract or, to mean a \
    constant, write its value"
-- wherever a clause can read a name
#guard ["requires cap == 1;", "ensures old(cap) == n;", "ensures minted == (n > 1 ? cap : n);",
    "ensures balances[keeper] == 0;", "ensures !(msg.sender == keeper);",
    "ensures forall (address a) a == keeper ==> balances[a] == 0;", "ensures minted == -(0 - cap);"].all
  fun clause => (namesRefused clause).any (·.startsWith "line 2, column 28: '")
#guard (namesRefused "" "invariant minted <= cap;").any (·.startsWith "line 1, column 10: 'cap'")
#guard (namesRefused "update g = cap;" "ghost uint256 g = 0; invariant g == 0;").any
  (·.startsWith "line 2, column 28: 'cap'")
-- the other names, and all of them if they mean nothing else
#guard namesRefused "reverts_if n > minted; ensures minted == n;" == none
#guard namesRefused "reverts_if n > cap; reverts_if n > limits.max;" (hidden := []) == none

/-- Why the specification of `move`, or of the other functions, is refused for its names. In the contract,
    they are `move(uint256 from, uint256 to) returns (uint256 left, uint256 moved)`, `move(uint256, bool from)`,
    `both(Limits a, Limits b)`, `deposit(uint256 assets) returns (uint256 shares)`,
    `label(uint256 id) returns (string, uint256 size)`, and the getter `keys(address owner)` of a struct whose
    first member is `owner`. -/
def orderRefused (f : String) : Option String :=
  let headers := [⟨"move", [(.uint 256, "from"), (.uint 256, "to")], .several [(.uint 256, "left"), (.uint 256, "moved")]⟩,
    ⟨"move", [(.uint 256, ""), (.bool, "from")], .nothing⟩,
    ⟨"both", [(.struct "Limits", "a"), (.struct "Limits", "b")], .nothing⟩,
    ⟨"deposit", [(.uint 256, "assets")], .one (.uint 256) "shares"⟩,
    ⟨"label", [(.uint 256, "id")], .other ["string memory", "uint256"] ["", "size"]⟩,
    ⟨"keys", [(.address, "owner")], .several [(.address, "owner"), (.uint 256, "since")]⟩]
  match checkOrder withHidden headers s!"spec C \{ function {f} \{ } }" with
  | .error e => some e
  | .ok _ => none

#guard orderRefused "move(uint256 to, uint256 from) returns (uint256 left, uint256 moved)" ==
  some "line 1, column 10: 'to' is parameter 1 of move here, but parameter 2 in the contract"
#guard orderRefused "move(uint256 from, uint256 to) returns (uint256 moved, uint256 left)" ==
  some "line 1, column 10: 'moved' is return value 1 of move here, but return value 2 in the contract"
#guard orderRefused "both(Limits b, Limits a)" ==
  some "line 1, column 10: 'b' is parameter 1 of both here, but parameter 2 in the contract"
-- one of the names is enough
#guard orderRefused "move(uint256 to, uint256 x) returns (uint256 left, uint256 moved)" ==
  some "line 1, column 10: 'to' is parameter 1 of move here, but parameter 2 in the contract"
-- a parameter with the name of a return value, and the other way round
#guard orderRefused "deposit(uint256 shares) returns (uint256)" ==
  some "line 1, column 10: 'shares' is parameter 1 of deposit here, but return value 1 in the contract"
#guard orderRefused "label(uint256 size)" ==
  some "line 1, column 10: 'size' is parameter 1 of label here, but return value 2 in the contract"
#guard orderRefused "move(uint256 a, uint256 b) returns (uint256 from, uint256 c)" ==
  some "line 1, column 10: 'from' is return value 1 of move here, but parameter 1 in the contract"
-- the contract's names, others, and those of an overload
#guard ["move(uint256 from, uint256 to) returns (uint256 left, uint256 moved)",
    "move(uint256 a, uint256 b) returns (uint256 c, uint256 d)",
    "move(uint256 a, uint256 to) returns (uint256 left, uint256 d)",
    "move(uint256 to, bool from)", "both(Limits a, Limits b)", "deposit(uint256 assets) returns (uint256 shares)",
    "deposit(uint256 amount) returns (uint256)", "label(uint256 id)",
    "keys(address owner) returns (address ret0, uint256 since)",
    "keys(address user) returns (address owner, uint256 since)"].all fun f => orderRefused f == none

end RatsolTest.Verify.Input
