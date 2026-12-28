import Ratsol.Axioms
import Ratsol.VC.Meets
import Ratsol.Yul.Elab

/-!
# `vc_meets` on an invariant between a field and a multiple of another field of its slot

`solc`'s output for

```
uint128 a; uint128 b;
function f() external {}
function set(uint128 x) external { b = x * 2; a = x; }
function setA(uint128 x) external { a = x; }
```

with the invariant `b == a * 2`. It is a hypothesis of every function, also of `f`, which does nothing.
Also without the invariant, with the multiple stated of a parameter that is equal to the field, and with
signed fields. The controls: `setA` does not keep the invariant for every `x`, and `set` does not keep
`b == a * 3`.
-/

namespace RatsolTest.VC.Multiples

open Ratsol.Abi Ratsol.Spec

def code : EvmYul.Yul.Ast.YulContract := yul_runtime% "object \"M\" {
  code { }
  object \"M_deployed\" {
    code {
      {
        if gt(calldatasize(), 3)
        {
          switch shr(224, calldataload(0))
          case 0x26121ff0 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            return(0, 0)
          }
          case 0x4178462f {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value := calldataload(4)
            let _1 := and(value, 0xffffffffffffffffffffffffffffffff)
            if iszero(eq(value, _1)) { revert(0, 0) }
            let _2 := shl(1, value)
            if iszero(eq(and(_2, 0xfffffffffffffffffffffffffffffffe),
              and(_2, 0x01fffffffffffffffffffffffffffffffe)))
            {
              mstore(0, shl(224, 0x4e487b71))
              mstore(4, 0x11)
              revert(0, 0x24)
            }
            sstore(0, or(and(and(shl(129, value), not(0x01ffffffffffffffffffffffffffffffff)),
              not(0xffffffffffffffffffffffffffffffff)), _1))
            return(0, 0)
          }
          case 0x01020304 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let value := calldataload(4)
            let _1 := and(value, 0xffffffffffffffffffffffffffffffff)
            if iszero(eq(value, _1)) { revert(0, 0) }
            sstore(0, or(and(sload(0), not(0xffffffffffffffffffffffffffffffff)), _1))
            return(0, 0)
          }
        }
        revert(0, 0)
      }
    }
  }
}"

def iface : Interface :=
  { contract := "M"
    vars := [⟨"a", .uint 128⟩, ⟨"b", .uint 128⟩]
    selectors := [("f()", 0x26121ff0), ("set(uint128)", 0x4178462f), ("setA(uint128)", 0x01020304)]
    unselected := [] }

theorem multiples_meets : Meets iface code "spec M {
    invariant b == a * 2;
    function f() { reverts_if msg.value != 0; ensures a == old(a) && b == old(b); }
    function set(uint128 x) {
      reverts_if msg.value != 0 || x * 2 >= 2 ** 128; ensures a == x; }
    function setA(uint128 x) { requires x == a; reverts_if msg.value != 0; } }" := by
  vc_meets

#assert_proved multiples_meets

-- `b` is a multiple of `x`, and only `x == a` makes it one of the field
example : Meets iface code "spec M {
    function f() { reverts_if msg.value != 0; }
    function set(uint128 x) { requires false; }
    function setA(uint128 x) {
      requires x == a; requires b == x * 2; reverts_if msg.value != 0; ensures b == a * 2; } }" := by
  vc_meets

-- `int128` fields
example : Meets { iface with vars := [⟨"a", .int 128⟩, ⟨"b", .int 128⟩] } code "spec M {
    invariant b == a * 2;
    function f() { reverts_if msg.value != 0; ensures a == old(a) && b == old(b); }
    function set(uint128 x) { requires false; }
    function setA(uint128 x) { requires false; } }" := by
  vc_meets

-- `setA` for any `x`, and only it
/--
setA(uint128): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets iface code "spec M {
    invariant b == a * 2;
    function f() { reverts_if msg.value != 0; }
    function set(uint128 x) { reverts_if msg.value != 0 || x * 2 >= 2 ** 128; }
    function setA(uint128 x) { reverts_if msg.value != 0; } }" := by
  vc_meets

-- with the factor 3, `f` keeps the invariant and `set` does not
/--
set(uint128): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets iface code "spec M {
    invariant b == a * 3;
    function f() { reverts_if msg.value != 0; ensures a == old(a) && b == old(b); }
    function set(uint128 x) { reverts_if msg.value != 0 || x * 2 >= 2 ** 128; }
    function setA(uint128 x) { requires false; } }" := by
  vc_meets

end RatsolTest.VC.Multiples
