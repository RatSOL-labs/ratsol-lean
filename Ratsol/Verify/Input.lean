import Ratsol.Solc.Creation
import Ratsol.Solc.CrossCheck
import Ratsol.Solc.Headers
import Ratsol.Solc.Names
import Ratsol.Spec.Statement
import Ratsol.Yul.Lower
import Ratsol.Verify.Result
import Ratsol.Verify.Environment
import Ratsol.Verify.Calldata
import Ratsol.Verify.Memory
import SolcVersions

/-!
# From `solc`'s output and a specification to what Lean is asked to prove

`prepare` reads `solc`'s standard JSON output for one contract, and the text of a specification,
and either stops with a result (`ERROR` or `UNSUPPORTED`, and whatever it learned before stopping)
or returns what the theorem is stated about: the contract's Yul text, its interface and the
specification text. In order:

1. The output must be JSON without errors from `solc`, and name the contract exactly once.
2. The contract must be compiled by a supported release of `solc`, via IR, for the EVM version that goes
   with the release (`checkCompiler`).
3. Its Yul, bytecode and metadata are read and hashed for the report.
4. Its declarations must be in the supported subset (`UNSUPPORTED` otherwise), and Lean's storage
   layout and selectors must agree with `solc`'s (`ERROR` otherwise). A `fallback` must not take the
   calldata as a parameter (`unselected`), and its source must not read calldata besides its
   parameters, nor set a calldata variable in inline assembly (`checkCalldata`) (`UNSUPPORTED` otherwise).
5. Its code must not use a builtin that the EVM version it is compiled for lacks (`checkEvmVersion`)
   (`ERROR` otherwise). Its runtime and creation code must not use what the model has only a default for, such as the
   block's timestamp, other contracts, loops or recursion (`checkCode`), and its Yul must be in the
   subset the parser reads (`UNSUPPORTED` otherwise). Its creation code must return `solc`'s runtime
   code (`checkReturn`) (`UNSUPPORTED` otherwise). Neither may use memory so far out that no gas pays for
   it (`checkMemory`) (`UNSUPPORTED` otherwise). The runtime code of a function must read no
   calldata but its selector and arguments, if the source has inline assembly (`checkReads`)
   (`UNSUPPORTED` otherwise).
6. The specification must check against the contract's interface (`ERROR` otherwise). If it has an
   invariant, the creation code must not have loops or recursion either, nor inline assembly that can
   read bytes sent after the constructor's arguments (`checkInitcode`) (`UNSUPPORTED` otherwise).
   The structs it names for parameters and return values must be the contract's (`checkStructs`), and so
   must the order of their names (`checkOrder`). A variable it reads must not have a name that means
   something else in the contract (`checkNames`).
   If the code or the specification reads `address(this)`, the interface says so, which makes the
   theorems about any address of the contract (`checkSpec`).

The interface passed on is the declarations from the AST with the selectors Lean computes, which
step 4 checked against `solc`'s.

The reason of an `UNSUPPORTED` result names the construct with its file and, if the texts of the
sources are given, its line.
-/

namespace Ratsol.Verify

open Lean (Json)
open Ratsol.Solc Ratsol.Spec

/-- What Lean is asked to prove, and what the report says about it. -/
structure Prepared where
  source : String
  name : String
  compiler : Compiler
  hashes : Hashes
  /-- `solc`'s `irOptimized` for the contract. -/
  yul : String
  spec : String
  iface : Interface
  /-- The signatures of the specified functions, in the order written. -/
  functions : List String
  /-- Whether the specification has an invariant: the theorem about the functions then says that
      they keep it, and a second one is needed, that the deployment establishes it. -/
  invariant : Bool := false
  /-- The types of the constructor's parameters, or why they are outside the supported subset. Only
      the theorem about the deployment needs them. -/
  constructorParams : Except String (List Ratsol.Abi.SolType) := .ok []

/-- How a result starts when the specification has been read. -/
def initial (spec : String) : Result :=
  { status := .error, reason := none, hashes := { specification := specHash spec } }

/-- Stops with `status` and `reason`, keeping what `r` already knows. -/
def stop {α : Type} (r : Result) (status : Status) (reason : String) : Except Result α :=
  .error { r with status, reason := some reason }

/-- Turns an error message into a stop. -/
def orStop {α : Type} (r : Result) (status : Status) (context : String) :
    Except String α → Except Result α
  | .ok a => .ok a
  | .error e => stop r status s!"{context}: {e}"

/-- Contract `name` in the output: its source unit, if exactly one contract has that name. -/
def findContract (r : Result) (out : Json) (name : String) : Except Result String := do
  let all ← orStop r .error "solc's output" (contractNames out)
  match all.filter (·.2 == name) with
  | [(source, _)] => pure source
  | [] =>
    let names := ", ".intercalate (all.map fun (s, n) => s!"{s}:{n}")
    stop r .error s!"solc's output has no contract named {name} (it has: {names})"
  | several =>
    let sources := ", ".intercalate (several.map (·.1))
    stop r .error s!"several contracts are named {name}, in {sources}"

/-- Checks that the contract was compiled by a supported release of `solc`, via IR, for the EVM version
    that goes with it (`SolcVersions.supported`). -/
def checkCompiler (r : Result) (c : Compiler) : Except Result Unit := do
  let releases := SolcVersions.supported
  let some release := releases.find? (·.longVersion == c.version)
    | let range := match releases.head?, releases.getLast? with
        | some first, some last => s!"{first.version} to {last.version}"
        | _, _ => "of no version"
      stop r .error s!"the contract was compiled by solc {c.version}; ratsol verify supports only the \
        releases of solc {range}"
  unless c.viaIR do
    stop r .error "the contract was not compiled via IR (viaIR); ratsol verify proves properties \
      of the Yul solc produces, which the legacy pipeline does not use"
  unless c.evmVersion == release.evmVersion do
    stop r .error s!"the contract was compiled for the EVM version {c.evmVersion}; with solc \
      {release.version}, ratsol verify supports only {release.evmVersion}"

/-- Contract `name` in `solc`'s output, compiled by a supported compiler. -/
structure Compiled where
  /-- `solc`'s whole output. -/
  out : Json
  source : String
  name : String
  /-- The contract's entry in the output. -/
  entry : Json
  compiler : Compiler
  /-- The source files, for the places in reasons. -/
  sources : Sources

/-- Steps 1 and 2: finds contract `name` in `solc`'s output `outText` and checks its compiler.
    Returns it with `r` and what it learned. `texts` are the texts of the source files, by name. -/
def readCompiled (r : Result) (outText name : String) (texts : List (String × ByteArray) := []) :
    Except Result (Result × Compiled) := do
  let out ← orStop r .error "solc's output is not JSON" (Json.parse outText)
  let sources := Sources.read out texts
  let errors := compileErrors out
  unless errors.isEmpty do stop r .error s!"solc reported errors:\n{"\n".intercalate errors}"
  let source ← findContract r out name
  let r := { r with contract := some (source, name) }
  let entry ← orStop r .error "solc's output" (contractEntry out source name)
  let compiler ← orStop r .error "solc's output" (readCompiler entry)
  let r := { r with compiler := some compiler }
  checkCompiler r compiler
  if refersToLibrary entry then
    let calls := (constructs out source name sources).filter (·.yul.contains linkerSymbol)
    let places := calls.map fun c => c.found.render
    let which := if places.isEmpty then "" else s!": {", ".intercalate places}"
    stop r .unsupported s!"the contract uses a library, which is outside the supported subset{which}"
  return (r, { out, source, name, entry, compiler, sources })

/-- Which of `receive` and `fallback` a contract has. Refuses what a specification cannot describe: a
    `fallback` that takes the calldata as a parameter, and one of the two next to a function of the
    same name (`function fallback()`), which has the same signature in a report. -/
def unselected (c : Contract) : Except String (List Syntax.Unselected) :=
  c.unselected.mapM fun f => do
    let u : Syntax.Unselected ← match f.name with
      | "receive" => pure .receive
      | "fallback" => pure .fallback
      | _ => throw s!"it has a `fallback` function{f.place} that takes the calldata as a parameter, which a \
          specification cannot describe"
    if c.decls.functions.any (·.signature == u.name ++ "()") then
      throw s!"it has a `{u.name}` function{f.place} and a function named {u.name}(), which a \
        specification cannot tell apart"
    return u

/-- Step 4: the contract, and its interface from its declarations. -/
def readInterface (r : Result) (c : Compiled) : Except Result (Contract × Interface) := do
  let outside := "the contract is outside the supported subset"
  let contract ← orStop r .unsupported outside (readContract c.out c.source c.name c.sources)
  let diffs := (check contract).filter (!·.ok)
  unless diffs.isEmpty do
    stop r .error s!"solc's storage layout, selectors or event topics differ from Lean's:\n\
      {"\n".intercalate (diffs.map Finding.render)}"
  let unselected ← orStop r .unsupported outside (unselected contract)
  return (contract, {
    contract := c.name
    vars := contract.decls.vars
    selectors := contract.decls.functions.map fun f => (f.signature, Ratsol.Abi.selector f.signature)
    unselected
    immutables := contract.decls.immutables
    structs := contract.decls.structs
    events := contract.events })

/-- Step 6: the specification `spec` checked against the interface `iface`, and that interface with
    `ownAddress` set if the code reads the contract's address (`codeReads`) or the specification
    does, and without the events if no clause names one. A specification that checks only for an interface
    with `ownAddress` is one that reads it. -/
def checkSpec (iface : Interface) (codeReads : Bool) (spec : String) :
    Except String (Interface × Checked) :=
  let fixed := { iface with ownAddress := false }
  let any := { iface with ownAddress := true }
  let withEvents (iface : Interface) (checked : Checked) : Interface × Checked :=
    if checked.functions.all (·.emits.isEmpty) then ({ iface with events := [] }, checked)
    else (iface, checked)
  match codeReads, checkText fixed spec with
  | false, .ok checked => .ok (withEvents fixed checked)
  | _, _ => (checkText any spec).map (withEvents any)

/-- Refuses a specification `spec` that names another struct than the contract for a parameter or a return
    value. The signature has only the types of the members, so it is the same for two structs whose
    members have other names, or the same names in another order: `next.maxDebt` would then be another
    member than in the contract. `headers` are the contract's functions, and `spec` checks against `iface`. -/
def checkStructs (iface : Interface) (headers : List Header) (spec : String) : Except String Unit := do
  let structOf : Ratsol.Abi.SolType → Option String
    | .struct x => some x
    | _ => none
  for f in (← Parser.parse spec).functions do
    let full (ps : List Syntax.Param) : Except String (List Ratsol.Abi.SolType) :=
      match Resolve.withStructs iface.structs f.pos ps with
      | .ok ps => .ok (ps.map (·.type))
      | .error e => .error (e.render spec)
    let params ← full f.params
    let returns ← full f.returns
    if (params ++ returns).all (structOf · |>.isNone) then continue
    let tuples := Ratsol.Layout.structTuples iface.structs
    let signature (ts : List Ratsol.Abi.SolType) := Ratsol.Abi.signature f.name ts tuples
    let some h := headers.find? fun h => h.name == f.name && signature (h.params.map (·.1)) == signature params
      | continue
    let returned := match h.returned with
      | .one t _ => [t]
      | .several ts => ts.map (·.1)
      | _ => []
    for (what, written, declared) in
        [("a parameter", params, h.params.map (·.1)), ("a return value", returns, returned)] do
      for (w, d) in written.zip declared do
        if let (some w, some d) := (structOf w, structOf d) then
          if w != d then
            throw ((⟨f.pos, s!"{what} of {f.name} is the struct {d}, not {w}"⟩ : Ratsol.Yul.Lexer.Error).render spec)

/-- The names that an expression reads: variables, or paths to their members. -/
def namesIn : Syntax.Expr → List String
  | .name x | .sum x => [x]
  | .index a b | .bin _ a b => namesIn a ++ namesIn b
  | .member e _ | .old e | .not e | .all _ _ e => namesIn e
  | .cond c a b => namesIn c ++ namesIn a ++ namesIn b
  | .num _ | .bool _ | .sender | .value | .self | .zeroAddress | .result | .max _ | .min _ => []

/-- Refuses a specification `spec` that reads one of the variables `hidden`, whose name means something else
    in the contract (`Ratsol.Solc.hiddenVariables`), such as a constant. `n > cap` would then be about a
    `private` variable of a base contract, and not about the `cap` of the contract. `spec` checks against an
    interface with the structs `structs`, so no parameter or variable of its own has the name of a
    state variable. -/
def checkNames (structs : List Ratsol.Layout.StructDecl) (hidden : List HiddenVariable) (spec : String) :
    Except String Unit := do
  let file ← Parser.parse spec
  for c in file.functions.flatMap (·.clauses) ++ file.invariants do
    let args := match c.kind with
      | .emits _ args => args
      | _ => []
    for x in (c.expr :: args).flatMap namesIn do
      let meant := hidden.find? fun h =>
        (Ratsol.Layout.expand structs [h.decl]).any (·.name == x) && (!h.qualifier || x != h.decl.name)
      if let some h := meant then
        throw ((⟨c.pos, s!"'{x}' would be read from the private variable `{h.decl.name}` of \
          {h.owner.render}, but in {h.reader} `{h.decl.name}` is {h.other.render}. Rename one of them in the \
          contract or, to mean a constant, write its value"⟩ : Ratsol.Yul.Lexer.Error).render spec)

/-- Refuses a specification `spec` that gives a parameter or a return value the name that another one of the
    function has in the contract: for `move(address from, address to)`, `function move(address to, address from)`
    has the same signature, and its clauses would be about the wrong one. Other names are allowed.
    `headers` are the contract's functions, and `spec` checks against `iface`. -/
def checkOrder (iface : Interface) (headers : List Header) (spec : String) : Except String Unit := do
  let tuples := Ratsol.Layout.structTuples iface.structs
  let signature (f : String) (ts : List Ratsol.Abi.SolType) := Ratsol.Abi.signature f ts tuples
  -- each name with its place
  let places (params returns : List String) : List (String × String) :=
    [("parameter", params), ("return value", returns)].flatMap fun (what, names) =>
      names.zipIdx.filterMap fun (x, i) => if x == "" then none else some (x, s!"{what} {i + 1}")
  for f in (← Parser.parse spec).functions do
    if f.unselected.isSome then continue
    let params ← (Resolve.withStructs iface.structs f.pos f.params).mapError (·.render spec)
    let sig := signature f.name (params.map (·.type))
    let some h := headers.find? fun h => signature h.name (h.params.map (·.1)) == sig | continue
    let returned := match h.returned with
      | .one _ x => [x]
      | .several ts => ts.map (·.2)
      | .other _ names => names
      | .nothing => []
    let declared := places (h.params.map (·.2)) returned
    for (x, place) in places (f.params.map (·.name)) (f.returns.map (·.name)) do
      -- a getter can have a key and a member of the same name
      unless declared.contains (x, place) do
        if let some (_, other) := declared.find? (·.1 == x) then
          throw ((⟨f.pos, s!"'{x}' is {place} of {f.name} here, but {other} in the contract"⟩ :
            Ratsol.Yul.Lexer.Error).render spec)

/-- Refuses runtime code that reads an immutable of a contract that declares none: the theorem would
    be about the value 0. `solc` does not write such code. -/
def checkImmutables (iface : Interface) (runtime : List Ratsol.Yul.Cst.Stmt) : Except String Unit :=
  if iface.immutables.isEmpty && (stmtsCalls runtime).contains "loadimmutable" then
    .error "the runtime code reads an immutable, but the AST declares none"
  else .ok ()

/-- Refuses a contract whose source reads calldata besides its parameters, with `msg.data` or in inline
    assembly, or sets a calldata variable in inline assembly, which Solidity code then reads through, or
    could make a calldata pointer with a function pointer (`Ratsol.Solc.readCalldataPointers`). The
    theorem is about calldata that is exactly a selector and its encoded arguments, but a caller may add
    bytes after them. The code `solc` writes for the parameters does not look at those, and reverts if
    the arguments are too short or not values of their types; code that reads calldata itself may do
    anything with them. `checkReads` looks at the Yul for the same. This check comes first because it can
    name the place in the source. -/
def checkCalldata (c : Contract) : Except String Unit := do
  unless c.calldataReads.isEmpty do
    throw s!"its source, or a library or free function compiled with it, reads calldata directly \
      ({", ".intercalate (c.calldataReads.map (·.render))}), and a specification says nothing about calldata with \
      more than a function's arguments"
  unless c.calldataWrites.isEmpty do
    throw s!"its source, or a library or free function compiled with it, sets a calldata variable in inline \
      assembly ({", ".intercalate (c.calldataWrites.map (·.render))}), and could then read calldata after a \
      function's arguments, which a specification says nothing about"
  unless c.calldataPointers.isEmpty || c.assembly.isEmpty do
    throw s!"its source, or a library or free function compiled with it, has \
      {", ".intercalate (c.assembly.map (·.render))} and a pointer to a function with a calldata \
      parameter or return value ({", ".intercalate (c.calldataPointers.map (·.render))}). Inline assembly can \
      change what such a pointer calls, and the function could then read calldata that is not a valid argument"

/-- Refuses a contract if the runtime code of one of its functions reads other calldata than the function's
    selector and arguments (`Ratsol.Verify.Calldata.outsideArguments`), wherever its pointer comes from.
    `selectors` has the selector of each function. Without inline assembly, Solidity makes calldata
    pointers only from the parameters, so there is nothing to check; `solc` may keep one in memory, which
    `outsideArguments` does not follow. `receive` and `fallback` need no check: their theorems are about
    every calldata that runs them. -/
def checkReads (c : Contract) (selectors : List (String × Nat)) (runtime : List Ratsol.Yul.Cst.Stmt) :
    Except String Unit := do
  if c.assembly.isEmpty then return
  for f in c.decls.functions do
    let words := (Ratsol.Layout.expandTypes c.decls.structs f.params).length
    let some selector := selectors.lookup f.signature | throw s!"{f.signature} has no selector"
    if let some what := Calldata.outsideArguments runtime selector words then
      throw s!"the code of {f.signature} {what}, and a specification says nothing about calldata with \
        more than a function's arguments. Inline assembly can cause this: \
        {", ".intercalate (c.assembly.map (·.render))}"

/-- An expression of inline assembly, from its AST node. What is not read counts as an unknown variable. -/
partial def assemblyExpr (j : Json) : Ratsol.Yul.Cst.Expr :=
  let string (k : String) : String := (Constructs.str? j k).getD ""
  match string "nodeType" with
  | "YulLiteral" => match string "kind" with
    | "number" => .lit (.number (string "value"))
    | "bool" => .lit (.bool (string "value" == "true"))
    | _ => .var ""
  | "YulFunctionCall" =>
    let f := ((j.getObjVal? "functionName").toOption.bind (Constructs.str? · "name")).getD ""
    .call f ((Constructs.arr j "arguments").map assemblyExpr)
  | _ => .var ""

/-- Refuses a contract whose runtime or creation code uses memory that no gas pays for
    (`Ratsol.Verify.Memory.farAccesses`): on the EVM it fails there, and in the semantics it goes on.

    The Yul does not say where in the source an access comes from, so the reason names what can be the cause.
    That is the same builtin in inline assembly: the calls that are far by the numbers in them, or, if there
    are none, all but those that are near by the numbers in them. If there is no such call, the code around the
    access is `solc`'s, and its address or length comes from `new` or from a variable that inline assembly
    sets: `assembly` are its blocks. `code` is the source that the contract may run (`codeNodes`). -/
def checkMemory (assembly : List Found) (code : List Json) (constructs : List Construct)
    (creation runtime : List Ratsol.Yul.Cst.Stmt) (sources : Sources := []) : Except String Unit := do
  -- the calls in inline assembly, by name and place, each with the memory it uses
  let calls := (code.flatMap (nodesOfType "YulFunctionCall")).filterMap fun j =>
    match assemblyExpr j with
    | .call f args => some ((⟨s!"`{f}` in assembly", sources.at j⟩ : Found), Memory.places f (args.map (Memory.valueOf [])))
    | _ => none
  let isFar (f : Found) : Bool := calls.any fun (g, ps) => g == f && ps.any Memory.isFar
  let isNear (f : Found) : Bool := calls.all fun (g, ps) => g != f || ps.all Memory.isNear
  let check (part : String) (constructs : List Construct) (code : List Ratsol.Yul.Cst.Stmt) : List String :=
    let (named, other) := (Memory.farAccesses code).partitionMap fun f =>
      let found := (constructs.filter (·.yul == [f])).map (·.found)
      let certain := found.filter isFar
      let possible := if certain.isEmpty then found.filter (!isNear ·) else certain
      if possible.isEmpty then .inr f else .inl possible
    let sources := (constructs.filter (·.yul.contains newArray)).map (·.found) ++ assembly
    let cause := if sources.isEmpty then "" else s!", which can come from {" or ".intercalate (sources.map (·.render))}"
    named.map (fun fs => " or ".intercalate (fs.map (·.render))) ++
      if other.isEmpty then [] else [s!"{", ".intercalate other} in the {part} code{cause}"]
  let found := (check "runtime" (constructs.filter (·.runtime)) runtime ++
    check "creation" (constructs.filter (·.creation)) creation).eraseDups
  unless found.isEmpty do
    throw s!"it can use memory after the first 2^30 bytes ({"; ".intercalate found}). On the EVM that always runs \
      out of gas, but gas is not modelled, so a result would be about a call that goes on"

/-- The statements of `code` with those of the blocks among them in place, in the order they run. -/
partial def flatten (code : List Ratsol.Yul.Cst.Stmt) : List Ratsol.Yul.Cst.Stmt :=
  code.flatMap fun
    | .block b => flatten b
    | s => [s]

mutual
/-- The variables a statement assigns to, those in function definitions included. -/
partial def assignedIn : Ratsol.Yul.Cst.Stmt → List String
  | .assign names _ => names
  | .block b | .funDef _ _ _ b | .ifStmt _ b => assignedInAll b
  | .switchStmt _ cases dflt => (cases.map (·.2) ++ dflt.toList).flatMap assignedInAll
  | .forLoop i _ p b => assignedInAll i ++ assignedInAll p ++ assignedInAll b
  | _ => []

partial def assignedInAll (code : List Ratsol.Yul.Cst.Stmt) : List String := code.flatMap assignedIn
end

/-- Whether the creation code `code` can end a deployment only by returning the object `deployed`, as `solc`
    writes it: its only `return`, and no `stop`, in

    ```
    codecopy(p, dataoffset("D"), size)
    setimmutable(p, "7", v)  // for each place of an immutable
    return(p, size)
    ```

    where `p` is a variable or a number, and `size` is `datasize("D")` or a variable with that value. Nothing
    between the copy and the `return` can change the code, except for its immutables, which the theorems about
    the functions take any value for. If the constructor always reverts, the optimizer leaves no `return`, and no
    deployment succeeds. Other ways to end one, such as `selfdestruct`, are refused by `checkCode`. -/
def returnsRuntime (deployed : String) (code : List Ratsol.Yul.Cst.Stmt) : Bool :=
  let calls := stmtsCalls code
  let statements := (flatten code).filter fun | .funDef .. => false | _ => true
  let isObject : Ratsol.Yul.Cst.Expr → Bool
    | .lit (.string d) => d == deployed
    | _ => false
  let isSize : Ratsol.Yul.Cst.Expr → Bool
    | .call "datasize" [d] => isObject d
    | .var v =>
      !(assignedInAll code).contains v &&
        match statements.filter fun | .letDecl names _ => names.contains v | _ => false with
        | [.letDecl _ (some (.call "datasize" [d]))] => isObject d
        | _ => false
    | _ => false
  let samePlace : Ratsol.Yul.Cst.Expr → Ratsol.Yul.Cst.Expr → Bool
    | .var p, .var q => p == q
    | .lit p, .lit q => p == q
    | _, _ => false
  let ending := match statements.reverse with
    | .exprStmt (.call "return" [p, size]) :: before =>
      let copy := before.dropWhile fun
        | .exprStmt (.call "setimmutable" [q, _, _]) => samePlace p q
        | _ => false
      isSize size && match copy with
        | .exprStmt (.call "codecopy" [q, .call "dataoffset" [d], copied]) :: _ =>
          samePlace p q && isObject d && isSize copied
        | _ => false
    | _ => false
  !calls.contains "stop" && (!calls.contains "return" || calls.count "return" == 1 && ending)

/-- Refuses a contract whose constructor could deploy other code than `solc`'s runtime code, which every
    theorem and counterexample is about. In a constructor, `return` in inline assembly ends the deployment with
    the bytes it gives as the contract's code, and `stop` with no code. `creationAssembly` is the inline
    assembly that the creation code can run.

    The Yul is checked too (`returnsRuntime`), in case the source does not show it. `assembly` says whether any
    code compiled with the contract has inline assembly: without it, all of the creation code is `solc`'s own. -/
def checkReturn (creationAssembly : List Json) (assembly : Bool) (creation : Ratsol.Yul.Cst.Object)
    (sources : Sources := []) : Except String Unit := do
  let ends := creationAssembly.flatMap (builtinCallsIn ["return", "stop"] · sources)
  unless ends.isEmpty do
    throw s!"its constructor, or code that it can run, ends the deployment in inline assembly \
      ({", ".intercalate (ends.map (·.render)).eraseDups}). The contract could then have other code than the runtime \
      code `solc` writes, which a result is about"
  if assembly then
    unless returnsRuntime (← creation.deployed).name creation.code do
      throw "its creation code does not end as `solc` writes it, by returning the runtime code, which a \
        result is about. Inline assembly can cause this"

/-- Refuses a contract whose constructor could read what is sent after the creation code and the encoded
    arguments. The theorem about the deployment is about exactly these bytes, but whoever deploys may add
    more, and the deployed code stays the same. `solc`'s own code only decodes the arguments from them, so it
    takes inline assembly to read more, in what the creation code can run (`creationAssembly`):

    - `codesize` and `codecopy` read the added bytes;
    - if the constructor has parameters, `solc` first copies every byte after the creation code to memory, and
      moves the free memory pointer behind them. Assembly can then read them from there, or point a variable of
      Solidity to them, so none is allowed.

    `creation` is checked too, in case the source does not show such a builtin: `solc` writes one `codecopy`
    for the runtime code, and for a constructor with parameters another one and `codesize`, which its
    optimizer may repeat. A constructor whose parameters are outside the supported subset
    (`constructorParams`) counts as one with parameters. -/
def checkInitcode (constructorParams : Except String (List Ratsol.Abi.SolType)) (assembly : List Json)
    (creation : List Ratsol.Yul.Cst.Stmt) (sources : Sources := []) : Except String Unit := do
  let unsaid := "and the theorem about the deployment, which an invariant needs, says nothing about bytes sent \
    after the constructor's arguments"
  let reads := assembly.flatMap (builtinCallsIn ["codesize", "codecopy"] · sources)
  unless reads.isEmpty do
    throw s!"its constructor, or code that it can run, reads the creation code in inline assembly \
      ({", ".intercalate (reads.map (·.render)).eraseDups}), {unsaid}"
  let hasParams := match constructorParams with
    | .ok [] => false
    | _ => true
  if hasParams && !assembly.isEmpty then
    let places := assembly.map fun b => (⟨"inline assembly", sources.at b⟩ : Found).render
    throw s!"its constructor has parameters and can run {", ".intercalate places}. `solc` copies \
      everything sent after the creation code to memory, where inline assembly can read it, {unsaid}"
  let calls := stmtsCalls creation
  if (!hasParams && calls.contains "codesize") || calls.count "codecopy" > (if hasParams then 2 else 1) then
    throw s!"its creation code reads itself for more than the runtime code and the constructor's arguments, \
      {unsaid}"

/-- Reads `solc`'s output `outText` for contract `name` and the specification `spec`. `texts` are the
    texts of the source files, by name, for the lines in reasons. -/
def prepare (outText : String) (name : String) (spec : String)
    (texts : List (String × ByteArray) := []) : Except Result Prepared := do
  let (r, c) ← readCompiled (initial spec) outText name texts
  let artifacts ← orStop r .error "solc's output" (readArtifacts c.entry)
  let r := { r with hashes := { r.hashes with
    yul := Ratsol.Spec.Sha256.hashHex artifacts.irOptimized.toUTF8
    creationBytecode := keccak256Hex artifacts.creation
    runtimeBytecode := keccak256Hex artifacts.runtime } }
  let (contract, iface) ← readInterface r c
  orStop r .unsupported "the contract is outside the supported subset" (checkCalldata contract)
  let outside := "the Yul is outside the subset the parser reads"
  let creation ← orStop r .unsupported outside (Ratsol.Yul.readObject artifacts.irOptimized)
  let runtime ← orStop r .unsupported outside creation.deployed
  orStop r .error "solc's output" (checkEvmVersion c.compiler.evmVersion (creation.code ++ runtime.code))
  -- before the parser refuses a builtin, since this reason names what the source has
  let constructs := constructs c.out c.source name c.sources
  let checkCode (deployment : Bool) :=
    orStop r .unsupported "the contract uses what ratsol verify does not support"
      (checkCode constructs creation.code runtime.code deployment)
  checkCode (deployment := false)
  let chain ← orStop r .error "solc's output" (lineage c.out c.source name)
  let creationAssembly := creationAssembly c.out chain c.sources
  orStop r .unsupported "the contract is outside the supported subset"
    (checkReturn creationAssembly (!contract.assembly.isEmpty) creation c.sources)
  let _ ← orStop r .unsupported outside (Ratsol.Yul.readRuntime artifacts.irOptimized)
  let code ← orStop r .error "solc's output" (codeNodes c.out chain)
  orStop r .unsupported "the contract is outside the supported subset"
    (checkMemory contract.assembly code constructs creation.code runtime.code c.sources)
  orStop r .unsupported "the contract is outside the supported subset"
    (checkReads contract iface.selectors runtime.code)
  orStop r .error "solc's output" (checkImmutables iface runtime.code)
  let readsAddress := (stmtsCalls creation.code ++ stmtsCalls runtime.code).contains "address"
  let (iface, checked) ← orStop r .error "the specification does not check"
    (checkSpec iface readsAddress spec)
  let headers ← orStop r .error "solc's output" (readHeaders c.out c.source name)
  let hidden ← orStop r .error "solc's output" (hiddenVariables c.out chain c.sources)
  orStop r .error "the specification does not check" do
    checkStructs iface headers spec
    checkOrder iface headers spec
    checkNames iface.structs hidden spec
  if checked.hasInvariant then
    checkCode (deployment := true)
    orStop r .unsupported "the contract is outside the supported subset"
      (checkInitcode contract.constructorParams creationAssembly creation.code c.sources)
  return { source := c.source, name, compiler := c.compiler, hashes := r.hashes,
           yul := artifacts.irOptimized, spec, iface,
           functions := checked.functions.map FunSpec.signature,
           invariant := checked.hasInvariant,
           constructorParams := contract.constructorParams }

end Ratsol.Verify
