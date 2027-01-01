import Ratsol.Verify.Calldata

/-!
# Which calldata the runtime code of a function reads

`outsideArguments` on small runtime codes in the shape `solc` writes, run by `#guard`.
-/

namespace RatsolTest.Verify.Calldata

open Ratsol.Verify.Calldata

/-- What `code` depends on after `words` words of arguments, or why it cannot be read. -/
def outside (code : String) (words := 1) : Option String :=
  match Ratsol.Yul.readObject ("object \"C\" { code { } object \"C_deployed\" { code { " ++ code ++ " } } }") with
  | .error e => some s!"not read: {e}"
  | .ok o => match o.deployed with
    | .error e => some s!"not read: {e}"
    | .ok o => outsideArguments o.code 0xabcdef01 words

def after (byte : Nat) : Option String := some s!"reads calldata at byte {byte}, after its arguments"
def unknownPosition : Option String := some "reads calldata at a position that is not known"
def onLength : Option String := some "depends on the length of the calldata"

/-- `solc`'s code around the body of a function with one word of arguments. -/
def dispatched (body : String) (functions := "") : String :=
  "{ mstore(64, memoryguard(128)) if gt(calldatasize(), 3) { switch shr(224, calldataload(0)) \
    case 0xabcdef01 { if callvalue() { revert(0, 0) } \
      if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) } " ++ body ++ " return(0, 0) } \
    case 0x01020304 { sstore(0, calldataload(68)) return(0, 0) } } revert(0, 0) } " ++ functions

/-! ## What a function may do -/

#guard outside (dispatched "sstore(0, calldataload(4))") == none
-- the code of another function does not matter, and a body that reads more does
#guard outside (dispatched "sstore(0, calldataload(36))") == after 36
#guard outside (dispatched "sstore(0, calldataload(5))") == after 5
#guard outside (dispatched "sstore(0, calldataload(36))") (words := 2) == none
-- the selector, and `msg.sig`
#guard outside "sstore(0, and(calldataload(0), shl(224, 0xffffffff)))" (words := 0) == none
#guard outside "sstore(0, calldataload(0))" (words := 0) == some "reads the first 32 bytes of the calldata"
#guard outside "sstore(0, calldataload(0))" == none
-- the other shapes of the check of the length
#guard ["if lt(calldatasize(), 4) { sstore(0, calldataload(99)) }", "if iszero(calldatasize()) { sstore(0, calldataload(99)) }",
  "if slt(sub(calldatasize(), 4), 32) { sstore(0, calldataload(99)) }",
  "if sgt(32, add(not(3), calldatasize())) { sstore(0, calldataload(99)) }",
  "if eq(calldatasize(), 35) { sstore(0, calldataload(99)) }"].all (outside · == none)
-- `solc` clears memory with the bytes after the calldata
#guard outside "calldatacopy(128, calldatasize(), 64)" == none
#guard outside "calldatacopy(128, 4, 32)" == none
#guard outside "calldatacopy(128, 4, 0) calldatacopy(128, 99, 0)" == none

/-! ## The length of the calldata -/

#guard ["sstore(0, calldatasize())", "if gt(calldatasize(), 36) { }", "if eq(calldatasize(), 36) { }",
  "mstore(calldatasize(), 0)", "switch calldatasize() case 36 { }", "let x := mul(calldatasize(), 2)",
  "sstore(0, calldataload(calldatasize()))", "sstore(0, calldataload(sub(calldatasize(), 32)))",
  "calldatacopy(0, 0, calldatasize())", "calldatacopy(0, sub(calldatasize(), 32), 32)",
  -- without a sign, 36 - 68 is a large number, and 68 - 68 is not
  "if lt(sub(calldatasize(), 68), 32) { }",
  "function f() -> r { r := calldatasize() } sstore(0, f())"].all (outside · == onLength)

/-! ## Where the position comes from -/

#guard outside "let p := 4 p := add(p, 32) sstore(0, calldataload(p))" == after 36
#guard outside "let p := 4 if caller() { p := 36 } sstore(0, calldataload(p))" == after 36
#guard outside "let p := 4 if caller() { p := 36 } sstore(0, calldataload(p))" (words := 2) == none
#guard outside "let p switch caller() case 0 { p := 4 } default { p := 36 } sstore(0, calldataload(p))" == after 36
#guard outside "calldatacopy(0, 4, 33)" == after 4
#guard ["mload(128)", "sload(0)", "calldataload(4)", "caller()", "add(4, mload(0))", "keccak256(0, 32)"].all fun e =>
  outside ("sstore(0, calldataload(" ++ e ++ "))") == unknownPosition
#guard outside "calldatacopy(0, 4, mload(0))" == some "copies calldata of a length that is not known"
-- addition wraps
#guard outside "sstore(0, calldataload(add(not(0), 5)))" == none
#guard outside "sstore(0, calldataload(not(0)))" == after (2 ^ 256 - 1)

/-! ## Functions -/

-- each call is looked at with its own arguments
#guard outside "sstore(f(4), f(4)) function f(p) -> r { r := calldataload(p) }" == none
#guard outside "sstore(f(4), f(36)) function f(p) -> r { r := calldataload(p) }" == after 36
#guard outside "sstore(0, calldataload(f())) function f() -> r { r := 4 if caller() { r := 36 leave } }" == after 36
#guard outside "sstore(0, calldataload(f())) function f() -> r { r := 4 leave r := 36 }" == none
-- a call that does not return ends the path
#guard outside "f() sstore(0, calldataload(99)) function f() { revert(0, 0) }" == none
#guard outside "if caller() { f() } sstore(0, calldataload(99)) function f() { revert(0, 0) }" == after 99
-- arguments run from the last to the first: one before a call that does not return does not run, one after it does
#guard outside "sstore(f(), g(99)) function f() -> r { return(0, 0) } function g(p) -> r { r := calldataload(p) }" == after 99
#guard outside "sstore(g(99), f()) function f() -> r { return(0, 0) } function g(p) -> r { r := calldataload(p) }" == none
#guard outside "h(f(), g(99)) function f() -> r { stop() } function g(p) -> r { sstore(0, calldataload(p)) } \
  function h(a, b) { }" == after 99
#guard outside "h(g(99), f()) function f() -> r { stop() } function g(p) -> r { sstore(0, calldataload(p)) } \
  function h(a, b) { }" == none
-- also inside another call, a condition, and a function that is called
#guard ["sstore(0, add(1, h(f(), g(99))))", "if h(f(), g(99)) { }", "switch h(f(), g(99)) case 0 { }",
  "let x := h(f(), g(99))", "let y := k()", "sstore(k(), 0)", "for { } h(f(), g(99)) { } { }", "for { } caller() { pop(k()) } { }",
  "for { } caller() { } { pop(k()) }", "for { pop(k()) } 1 { } { }", "pop(h(f(), sload(g(99))))", "pop(h(sload(f()), g(99)))"].all fun code =>
  outside (code ++ " function f() -> r { revert(0, 0) } function g(p) -> r { sstore(0, calldataload(p)) } \
    function h(a, b) -> r { } function k() -> r { r := h(f(), g(99)) }") == after 99
-- `solc`'s call of a function pointer: only the function with the pointer's number runs, if it is known
#guard outside "d(1, 4) function d(id, p) { switch id case 1 { g(p) } case 2 { h(p) } } \
  function g(p) { sstore(0, p) } function h(p) { sstore(0, calldataload(add(p, 32))) }" == none
#guard outside "d(2, 4) function d(id, p) { switch id case 1 { g(p) } case 2 { h(p) } } \
  function g(p) { sstore(0, p) } function h(p) { sstore(0, calldataload(add(p, 32))) }" == after 36
#guard outside "d(mload(0), 4) function d(id, p) { switch id case 1 { g(p) } case 2 { h(p) } } \
  function g(p) { sstore(0, p) } function h(p) { sstore(0, calldataload(add(p, 32))) }" == after 36
-- recursion: the arguments of a call inside count as unknown, and what it returns
#guard outside "sstore(0, f(4)) function f(n) -> r { if n { r := f(sub(n, 1)) } }" == none
#guard outside "sstore(0, f(4)) function f(p) -> r { if caller() { r := f(add(p, 32)) } r := calldataload(p) }" == unknownPosition
#guard outside "let x := f() function f() -> r { if caller() { r := f() sstore(0, r) leave } r := calldatasize() }" == onLength

/-! ## Loops -/

#guard outside "for { let i := 0 } lt(i, 3) { i := add(i, 1) } { sstore(i, calldataload(4)) }" == none
#guard outside "let p := 4 for { } caller() { p := add(p, 32) } { sstore(0, calldataload(p)) }" == unknownPosition
#guard outside "let p := 4 for { } caller() { } { if callvalue() { p := 36 break } } sstore(0, calldataload(p))"
  == unknownPosition
#guard outside "let n := 1 for { } caller() { } { n := calldatasize() }" == onLength

end RatsolTest.Verify.Calldata
