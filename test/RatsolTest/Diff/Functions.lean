import RatsolTest.Diff.Case

/-!
# Differential cases: Yul functions

`leave`, several return values, recursion, calls inside calls, the order in which arguments are
evaluated (right to left), and `return` or `revert` inside a function.
-/

namespace RatsolTest.Diff.Functions

open RatsolTest.Diff

/-- Appends digit `v` to a record of calls kept in slot 9, then returns `v`. -/
def record : YulFun := <yulf
  function record(v) -> r {
    sstore(9, add(mul(sload(9), 10), v))
    r := v
  } >

def cases : List DiffCase := [
  { name := "leaveSkipsRest"
    code := <yul { f() } >
    functions := [<yulf function f() { if 1 { leave } sstore(0, 5) } >] },
  { name := "leaveKeepsReturnValue"
    code := <yul {
      sstore(0, f(1))
      sstore(1, f(0))
    } >
    functions := [<yulf
      function f(x) -> r {
        r := 7
        if x { leave }
        r := 9
      } >] },
  { name := "leaveInsideLoop"
    code := <yul { sstore(0, f()) } >
    functions := [<yulf
      function f() -> r {
        for {} 1 {}
        {
          r := add(r, 1)
          if eq(r, 4) { leave }
        }
        r := 100
      } >] },
  { name := "multipleReturnValues"
    code := <yul {
      let a, b := sort2(9, 4)
      sstore(0, a)
      sstore(1, b)
    } >
    functions := [<yulf
      function sort2(x, y) -> lo, hi {
        lo := y
        hi := x
        if lt(x, y) {
          lo := x
          hi := y
        }
      } >] },
  { name := "recursion"
    code := <yul { sstore(0, fact(10)) } >
    functions := [<yulf
      function fact(n) -> r {
        r := 1
        if gt(n, 1) { r := mul(n, fact(sub(n, 1))) }
      } >] },
  { name := "nestedCalls"
    code := <yul { sstore(0, g(3)) } >
    functions := [
      <yulf function g(x) -> r { r := add(h(x), h(add(x, 1))) } >,
      <yulf function h(x) -> r { r := mul(x, x) } >] },
  { name := "calleeHasOwnScope"
    code := <yul {
      let x := 1
      let y := f(5)
      sstore(0, x)
      sstore(1, y)
    } >
    functions := [<yulf function f(a) -> b { let x := 40 b := add(a, x) } >] },
  { name := "argumentsRightToLeft"
    code := <yul { sstore(0, sub(record(1), record(2))) } >
    functions := [record] },
  { name := "nestedArgumentsRightToLeft"
    code := <yul { sstore(0, add(record(1), add(record(2), record(3)))) } >
    functions := [record] },
  { name := "callInLoopCondition"
    code := <yul {
      for {} lt(next(), 3) {} { sstore(1, add(sload(1), 10)) }
    } >
    functions := [<yulf function next() -> n { n := sload(0) sstore(0, add(n, 1)) } >] },
  { name := "returnInsideFunction"
    code := <yul {
      g()
      sstore(0, 1)
    } >
    functions := [<yulf function g() { sstore(1, 1) mstore(0, 7) return(0, 32) } >] },
  { name := "revertInsideFunction"
    code := <yul {
      sstore(0, 1)
      g()
    } >
    functions := [<yulf function g() { revert(0, 0) } >] },
  { name := "revertDataInsideFunction"
    code := <yul {
      mstore(0, 7)
      g()
    } >
    functions := [<yulf function g() { mstore(32, 0xabcd) revert(31, 33) } >] },
  { name := "invalidInsideFunction"
    code := <yul {
      sstore(0, 1)
      mstore(0, 7)
      g()
    } >
    functions := [<yulf function g() { invalid() } >] }
]

end RatsolTest.Diff.Functions
