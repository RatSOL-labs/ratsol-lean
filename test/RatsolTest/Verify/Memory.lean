import Ratsol.Verify.Input

/-!
# Memory that no gas pays for

`farAccesses` on small pieces of Yul, and the reasons `checkMemory` gives, run by `#guard`. What
`ratsol verify` says about contracts that `solc` compiled is in `test/Constructs` (`FarMemory.sol`).
-/

namespace RatsolTest.Verify.Memory

open Lean (Json)
open Ratsol.Solc Ratsol.Verify Ratsol.Verify.Memory

def statements (code : String) : Except String (List Ratsol.Yul.Cst.Stmt) :=
  (·.code) <$> Ratsol.Yul.readObject ("object \"C\" { code { " ++ code ++ " } object \"D\" { code { } } }")

/-- The builtins in `code` that use memory too far out. -/
def far (code : String) : List String :=
  match statements code with
  | .ok c => farAccesses c
  | .error e => [s!"not read: {e}"]

/-! ## The limit -/

#guard far "mstore(sub(0x40000000, 32), 1)" == []
#guard far "mstore(sub(0x40000000, 31), 1)" == ["mstore"]
#guard far "mstore8(0x3fffffff, 1)" == []
#guard far "mstore8(0x40000000, 1)" == ["mstore8"]
#guard far "log0(0, 0x40000000)" == []
#guard far "log0(0, 0x40000001)" == ["log0"]
-- the sum of address and length is not cut off at 2^256
#guard far "pop(mload(not(0)))" == ["mload"]
#guard far "log0(not(0), 2)" == ["log0"]

/-! ## The builtins, with memory at `p` -/

/-- Calls that use one byte or more at `p`, and the same with a length of 0. -/
def uses : List (String × String × String) := [
  ("keccak256", "pop(keccak256(p, 1))", "pop(keccak256(p, 0))"),
  ("calldatacopy", "calldatacopy(p, 0, 1)", "calldatacopy(p, 0, 0)"),
  ("codecopy", "codecopy(p, 0, 1)", "codecopy(p, 0, 0)"),
  ("datacopy", "datacopy(p, 0, 1)", "datacopy(p, 0, 0)"),
  ("mcopy", "mcopy(p, 0, 1)", "mcopy(p, 0, 0)"), ("mcopy", "mcopy(0, p, 1)", "mcopy(0, p, 0)"),
  ("log0", "log0(p, 1)", "log0(p, 0)"), ("log1", "log1(p, 1, 2)", "log1(p, 0, 2)"),
  ("log2", "log2(p, 1, 2, 3)", "log2(p, 0, 2, 3)"), ("log3", "log3(p, 1, 2, 3, 4)", "log3(p, 0, 2, 3, 4)"),
  ("log4", "log4(p, 1, 2, 3, 4, 5)", "log4(p, 0, 2, 3, 4, 5)"),
  ("return", "return(p, 1)", "return(p, 0)"), ("revert", "revert(p, 1)", "revert(p, 0)")]

#guard uses.all fun (f, call, empty) =>
  far ("let p := shl(200, 1) " ++ call) == [f] && far ("let p := not(0) " ++ empty) == [] &&
    far ("let p := 128 " ++ call) == [] && far ("let p := mload(64) " ++ call) == []
#guard far "setimmutable(shl(200, 1), \"7\", 1)" == ["setimmutable"]
-- a length that is not known may be 0, but every other one fails
#guard far "return(shl(200, 1), sload(0))" == ["return"]
#guard far "calldatacopy(mload(64), 0, shl(40, 1))" == ["calldatacopy"]
-- what is not an address or a length does not matter
#guard far "mstore(0, not(0)) mcopy(0, 0, 32) calldatacopy(0, not(0), 32) log1(0, 32, not(0)) sstore(not(0), not(0))" == []
-- each builtin once
#guard far "log0(not(0), 1) log0(not(0), 1) pop(mload(not(0)))" == ["log0", "mload"]

/-! ## Where the address comes from -/

#guard ["shl(200, 1)", "exp(2, 200)", "mul(0x100000, 0x100000)", "sub(0, 1)", "div(not(0), 3)", "xor(1, shl(99, 1))",
  "mod(not(0), shl(99, 1))", "sdiv(not(0), 1)", "sar(1, shl(255, 1))", "signextend(0, 0xff)", "\"abc\"", "hex\"01\"",
  "smod(not(0), 7)", "addmod(shl(99, 1), 1, not(0))", "mulmod(shl(99, 1), 1, not(0))", "memoryguard(0x8000000000)",
  -- of a word that is not known
  "or(sload(0), shl(200, 1))", "add(and(sload(0), 0xff), shl(200, 1))", "sub(shl(200, 1), caller())",
  "add(shl(200, 1), iszero(sload(0)))", "not(caller())", "shl(40, or(1, and(sload(0), 0xff)))",
  "mul(shl(99, 1), add(1, byte(0, sload(0))))"].all fun p =>
  far ("pop(mload(" ++ p ++ "))") == ["mload"]
#guard ["sload(0)", "calldataload(4)", "add(sload(0), shl(200, 1))", "mload(0)", "keccak256(0, 32)", "caller()",
  "and(shl(200, 1), sload(0))", "shr(190, shl(200, 1))", "add(shl(255, 1), shl(255, 1))", "add(not(31), 64)",
  "add(mload(64), not(31))", "byte(0, not(0))", "eq(shl(200, 1), sload(0))", "sub(calldatasize(), 4)",
  "signextend(0, 0x7f)", "smod(7, not(4))", "mulmod(shl(99, 1), 1, 7)", "mod(sload(0), 100)"].all fun p =>
  far ("pop(mload(" ++ p ++ "))") == []

-- a variable, also if only one branch makes it far
#guard far "let p := shl(200, 1) let q := p log0(q, 1)" == ["log0"]
#guard far "let p := shl(200, 1) p := 0 log0(p, 1)" == []
#guard far "let p := 0 if sload(0) { p := shl(200, 1) } log0(p, 1)" == ["log0"]
#guard far "let p := sload(0) if sload(1) { p := shl(200, 1) } log0(p, 1)" == ["log0"]
#guard far "let p switch sload(0) case 0 { } case 1 { p := shl(200, 1) } default { p := 32 } log0(p, 1)" == ["log0"]
-- a function: its argument, its value, and a value it leaves with early
#guard far "f(shl(200, 1)) function f(p) { log0(p, 1) }" == ["log0"]
#guard far "f(0) f(shl(200, 1)) function f(p) { g(add(p, 1)) } function g(p) { log0(p, 1) }" == ["log0"]
#guard far "log0(f(), 1) function f() -> r { r := not(0) }" == ["log0"]
#guard far "log0(f(), 1) function f() -> r { if sload(0) { r := not(0) leave } r := 5 }" == ["log0"]
-- a loop: the first round, and what does not change in it
#guard far "let p := shl(200, 1) for { } sload(0) { p := add(p, 32) } { mstore(p, 0) }" == ["mstore"]
#guard far "for { let i := 0 } lt(i, 3) { i := add(i, 1) } { mstore(shl(200, 1), i) }" == ["mstore"]
#guard far "for { let i := 0 } lt(i, 99) { i := add(i, 32) } { mstore(add(128, i), 0) }" == []
-- what follows the loop, and its body, run only if the condition lets them
#guard far "for { } f() { } { } log0(not(0), 1) function f() -> r { revert(0, 0) }" == []
#guard far "for { } 0 { } { log0(not(0), 1) }" == []
-- of many values, those too far out are not lost among the others
#guard far ("let p := 0 if sload(99) { p := shl(200, 1) } " ++
  String.join ((List.range 80).map fun i => s!"if sload({i}) \{ p := {i} } ") ++ "log0(p, 1)") == ["log0"]
-- `solc` calls a function pointer through a function that a call through a pointer can run again
#guard far "d(1, 0) function d(id, p) { switch id case 1 { d(2, not(0)) } case 2 { log0(p, 1) } }" == ["log0"]
-- recursion ends
#guard far "f(1) function f(n) { if n { f(sub(n, 1)) } log0(n, 1) }" == []

/-! ## Code that does not run -/

#guard far "if 0 { log0(not(0), 1) }" == []
#guard far "switch 3 case 1 { log0(not(0), 1) } default { }" == []
#guard far "revert(0, 0) log0(not(0), 1)" == []
#guard far "function f() { log0(not(0), 1) }" == []
#guard far "f() log0(not(0), 1) function f() { revert(0, 0) }" == []
-- arguments are evaluated from the last to the first
#guard far "sstore(f(), mload(not(0))) function f() -> r { return(0, 0) }" == ["mload"]
#guard far "sstore(mload(not(0)), f()) function f() -> r { return(0, 0) }" == []
-- `solc` refuses a length above 2^64 - 1, and a check by the source
#guard far "let n := shl(100, 1) if gt(n, 0xffffffffffffffff) { revert(0, 0) } calldatacopy(128, 0, n)" == []
#guard far "let p := 0 if sload(0) { p := shl(200, 1) } if gt(p, 100) { revert(0, 0) } log0(p, 1)" == []
#guard far "let p := 0 if sload(0) { p := shl(200, 1) } switch lt(p, 100) case 0 { } default { log0(p, 1) }" == []
-- the start of free memory can be used for something else in between
#guard far "let m := mload(64) mstore(64, shl(96, 1)) log0(0, 96) mstore(64, m) log0(m, 32)" == []

/-! ## Reasons -/

def number (n : String) : Json := json% {nodeType: "YulLiteral", kind: "number", value: $n}
def name (x : String) : Json := json% {nodeType: "YulIdentifier", name: $x}

/-- A call in inline assembly, on the given line of `a.sol`. -/
def call (f : String) (line : Nat) (args : List Json) : Json :=
  let src := s!"{line - 1}:1:0"
  let args := Json.arr args.toArray
  json% {nodeType: "YulFunctionCall", src: $src, functionName: {name: $f}, arguments: $args}

def sources : Sources :=
  Sources.read (json% {sources: {"a.sol": {id: 0}}}) [("a.sol", (String.ofList (List.replicate 9 '\n')).toUTF8)]

/-- What the reason names for the runtime code `runtime` and the calls `calls` in the source. -/
def reason (runtime : String) (calls : List Json) (others : List Construct := []) (assembly : List Found := []) :
    Option String := do
  let constructs := calls.filterMap fun j => do
    let (f, yul) ← Constructs.ofNode j
    return (⟨⟨f, sources.at j⟩, yul, true, true⟩ : Construct)
  match statements runtime with
  | .error e => some e
  | .ok code =>
    match checkMemory assembly calls (constructs ++ others) [] code sources with
    | .ok _ => none
    | .error e => do
      let rest ← (e.splitOn "2^30 bytes (")[1]?
      (rest.splitOn "). On the EVM")[0]?

#guard reason "log0(0, 1)" [call "log0" 2 [number "0", number "1"]] == none
#guard reason "log0(not(0), 1)" [call "log0" 2 [call "not" 2 [number "0"], number "1"]] == some "`log0` in assembly (a.sol:2)"
-- only the calls that are far, or else those that may be
#guard reason "log0(not(0), 1)" [call "log0" 2 [name "p", number "1"], call "log0" 3 [number "0", number "1"],
  call "log0" 4 [call "not" 4 [number "0"], number "1"]] == some "`log0` in assembly (a.sol:4)"
#guard reason "log0(not(0), 1)" [call "log0" 2 [name "p", number "1"], call "log0" 3 [number "0", number "1"],
  call "log0" 4 [name "q", number "1"]] == some "`log0` in assembly (a.sol:2) or `log0` in assembly (a.sol:4)"
-- an access that `solc` writes
#guard reason "calldatacopy(128, 0, shl(40, 1))" [] [⟨⟨"`new` for an array", " (a.sol:5)"⟩, [newArray], true, true⟩]
  == some "calldatacopy in the runtime code, which can come from `new` for an array (a.sol:5)"
#guard reason "pop(mload(not(0)))" [call "mload" 3 [number "64"]] [] [⟨"inline assembly", " (a.sol:3)"⟩]
  == some "mload in the runtime code, which can come from inline assembly (a.sol:3)"
#guard reason "pop(mload(not(0)))" [] == some "mload in the runtime code"

end RatsolTest.Verify.Memory
