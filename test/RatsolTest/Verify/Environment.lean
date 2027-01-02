import Ratsol.Verify.Environment

/-!
# Yul that `ratsol verify` refuses

`checkCode` on small objects in the shape `solc` writes, run by `#guard`. That `prepare`
stops with `UNSUPPORTED` on contracts `solc` compiled is checked end to end in ratsol-cli's tests.
-/

namespace RatsolTest.Verify.Environment

open Ratsol.Solc Ratsol.Verify

/-- An object with the given creation and runtime code. -/
def object (creation runtime : String) : String :=
  "object \"C\" { code { " ++ creation ++ " } object \"C_deployed\" { code { " ++ runtime ++ " } } }"

/-- Why the code is refused, or `none` if it is not. -/
def refused (creation runtime : String) (constructs : List Construct := [])
    (deployment := true) : Option String :=
  let check : Except String Unit := do
    let creation ← Ratsol.Yul.readObject (object creation runtime)
    checkCode constructs creation.code (← creation.deployed).code deployment
  match check with
  | .ok _ => none
  | .error e => some e

/-- A call of each builtin, with the number of arguments it takes. -/
def calls : List (String × String) := [
  ("timestamp", "timestamp()"), ("number", "number()"), ("chainid", "chainid()"),
  ("coinbase", "coinbase()"), ("prevrandao", "prevrandao()"), ("gaslimit", "gaslimit()"),
  ("basefee", "basefee()"), ("blobbasefee", "blobbasefee()"), ("blockhash", "blockhash(1)"),
  ("origin", "origin()"), ("gasprice", "gasprice()"), ("blobhash", "blobhash(0)"),
  ("gas", "gas()"), ("tload", "tload(0)"), ("balance", "balance(1)"),
  ("selfbalance", "selfbalance()"), ("extcodesize", "extcodesize(1)"),
  ("extcodecopy", "extcodecopy(1, 0, 0, 32)"), ("extcodehash", "extcodehash(1)"),
  ("call", "call(0, 1, 0, 0, 0, 0, 0)"), ("callcode", "callcode(0, 1, 0, 0, 0, 0, 0)"),
  ("staticcall", "staticcall(0, 1, 0, 0, 0, 0)"),
  ("delegatecall", "delegatecall(0, 1, 0, 0, 0, 0)"),
  ("create", "create(0, 0, 0)"), ("create2", "create2(0, 0, 0, 0)"),
  ("selfdestruct", "selfdestruct(1)"), ("returndatacopy", "returndatacopy(0, 0, 1)")]

-- every refused builtin has a call above
#guard calls.map (·.1) == unmodelledBuiltins.map (·.1)

/-- `call` as a statement: `extcodecopy`, `selfdestruct` and `returndatacopy` have no value. -/
def statement (f call : String) : String :=
  if ["extcodecopy", "selfdestruct", "returndatacopy"].contains f then call else s!"pop({call})"

-- each is refused on its own, in the runtime code and in the creation code, and named
#guard calls.all fun (f, call) =>
  ((refused "" (statement f call)).map (·.startsWith s!"the runtime code uses {f}")) == some true
#guard calls.all fun (f, call) =>
  ((refused (statement f call) "").map (·.startsWith s!"the creation code uses {f}")) == some true

-- all that are used are named, each once, with their Solidity names
#guard refused "sstore(0, timestamp())"
    "sstore(number(), number()) pop(call(gas(), 1, 0, 0, 0, 0, 0))" ==
  some "the runtime code uses number (block.number), gas (gasleft()), call; \
    the creation code uses timestamp (block.timestamp)"

-- wherever the call is written
#guard [
    "let x := add(1, timestamp())", "let x := 0 x := timestamp()", "{ { sstore(0, timestamp()) } }",
    "function f() -> r { r := timestamp() } sstore(0, f())",
    "if lt(timestamp(), 1) { }", "if 1 { sstore(0, timestamp()) }",
    "switch timestamp() case 0 { }", "switch 0 case 0 { sstore(0, timestamp()) } default { }",
    "switch 0 case 0 { } default { sstore(0, timestamp()) }"].all
  fun code => refused "" code == some "the runtime code uses timestamp (block.timestamp)"
#guard [
    "for { let i := timestamp() } 1 { } { }", "for { } timestamp() { } { }",
    "for { } 1 { sstore(0, timestamp()) } { }", "for { } 1 { } { sstore(0, timestamp()) }"].all
  fun code => refused "" code == some "the runtime code uses timestamp (block.timestamp)"

/-! ## Builtins that the EVM version does not have -/

/-- Why `code`, compiled for `evmVersion`, is refused, or `none` if it is not. -/
def refusedFor (evmVersion code : String) : Option String :=
  match Ratsol.Yul.readObject (object code "") >>= (checkEvmVersion evmVersion ·.code) with
  | .ok _ => none
  | .error e => some e

#guard [("mcopy", "mcopy(0, 32, 32)"), ("tload", "sstore(0, tload(0))"), ("tstore", "if 1 { tstore(0, 1) }"),
    ("blobhash", "pop(blobhash(0))"), ("blobbasefee", "function f() -> r { r := blobbasefee() }")].all
  fun (f, code) => refusedFor "cancun" code == none &&
    refusedFor "shanghai" code == some s!"the code uses {f}, which the EVM version shanghai does not have"
-- a function of inline assembly, as `solc` names it
#guard refusedFor "shanghai" "function usr$mcopy(a) { sstore(a, 1) } usr$mcopy(0)" == none

/-! ## Loops and recursion -/

def loop : Construct := ⟨⟨"a `for` loop", " (a.sol:7)"⟩, [forLoop], true, true⟩
def recursive : Construct := ⟨⟨"the recursive function `f`", " (a.sol:9)"⟩, [recursion], true, true⟩

-- in runtime code and inside functions, if the source has them
#guard refused "" "function f() { if 1 { for { } 1 { } { } } } f()" [loop, recursive] ==
  some "a `for` loop (a.sol:7)"
-- loops that only `solc` wrote, and source loops that are not in the Yul, are not refused
#guard refused "" "for { } 1 { } { }" [recursive] == none
#guard refused "" "f() function f() { f() }" [loop] == none
#guard refused "" "sstore(0, 1)" [loop, recursive] == none

-- in creation code only if there is a theorem about the deployment
#guard refused "for { } 1 { } { } f() function f() { f() }" "" [loop, recursive] ==
  some "a `for` loop (a.sol:7), the recursive function `f` (a.sol:9)"
#guard refused (deployment := false) "for { } 1 { } { } f() function f() { f() }" ""
  [loop, recursive] == none
#guard refused (deployment := false) "for { } 1 { } { sstore(0, timestamp()) }" "" [loop] ==
  some "the creation code uses timestamp (block.timestamp)"
-- the constructor's loop is not named for a loop in the runtime code
#guard refused "for { } 1 { } { }" "for { } 1 { } { }" (deployment := false)
  [{ loop with runtime := false }, ⟨⟨"a `while` loop", " (a.sol:8)"⟩, [forLoop], false, true⟩] ==
  some "a `while` loop (a.sol:8)"

-- a function that calls itself, or another one that calls it back; not one that is called twice
#guard refused "" "f() function f() { if calldatasize() { f() } }" [recursive] ==
  some "the recursive function `f` (a.sol:9)"
#guard refused "" "f() function f() { g() } function g() { h(1) } function h(x) { sstore(0, k()) } \
  function k() -> r { g() }" [recursive] == some "the recursive function `f` (a.sol:9)"
#guard refused "" "f() g() function f() { g() } function g() { h() } function h() { }" [recursive]
  == none

-- what only creation code can read is refused in runtime code
#guard refused "codecopy(0, dataoffset(\"C_deployed\"), datasize(\"C_deployed\"))" "" == none
#guard refused "" "pop(codesize())" == some "the runtime code uses codesize"

/-! ## Naming what the source has -/

def timestamp : Construct := ⟨⟨"`block.timestamp`", " (a.sol:3)"⟩, ["timestamp"], true, true⟩
def hash : Construct := ⟨⟨"`sha256`", " (a.sol:5)"⟩, ["staticcall", "gas", "returndatacopy"], true, true⟩

-- a construct is named instead of its Yul, whichever part has it, and one without any there is not
#guard refused "sstore(0, timestamp())" "pop(staticcall(gas(), 2, 0, 0, 0, 32))"
    [timestamp, hash, loop] == some "`block.timestamp` (a.sol:3), `sha256` (a.sol:5)"
-- the return data `solc` copies after a call belongs to the call; in assembly, it has a name of its own
#guard refused "" "if iszero(staticcall(gas(), 2, 0, 0, 0, 32)) { returndatacopy(0, 0, returndatasize()) }"
    [hash] == some "`sha256` (a.sol:5)"
#guard refused "" "returndatacopy(0, 0, 1)"
    [⟨⟨"`returndatacopy` in assembly", " (a.sol:6)"⟩, ["returndatacopy"], true, true⟩] ==
  some "`returndatacopy` in assembly (a.sol:6)"
-- for each part on its own: the constructor's construct does not account for the runtime code's Yul
#guard refused "" "sstore(0, timestamp())" [{ timestamp with runtime := false }] ==
  some "the runtime code uses timestamp (block.timestamp)"
-- the Yul no construct accounts for is named after them
#guard refused "" "sstore(0, timestamp()) pop(chainid())" [timestamp] ==
  some "`block.timestamp` (a.sol:3); the runtime code uses chainid (block.chainid)"
-- constructs alone refuse nothing
#guard refused "" "sstore(0, 1)" [timestamp, hash, loop] == none

-- what a theorem holds for every value of, and what it is about, is not refused
#guard refused "sstore(0, caller()) return(0, 0)"
  "sstore(calldataload(4), add(sload(0), callvalue())) log0(0, 0) pop(returndatasize()) \
    mstore(0, calldatasize()) tstore(0, 1) revert(0, keccak256(0, 32))" == none

-- nor is a name that only looks like one, in a function, a variable or a string
#guard refused "" "function fun_timestamp() -> number { number := 1 } \
  sstore(0, fun_timestamp()) mstore(0, \"timestamp()\")" == none

end RatsolTest.Verify.Environment
