import Ratsol.Axioms
import Ratsol.VC.Meets
import Ratsol.Yul.Elab

/-!
# `vc_meets` on a value chosen by a `bool`

Two functions, in the shape of `solc`'s output for

```
uint32 tag; bytes1 b;   // slot 0
uint256 total;          // slot 1
bool flag;              // slot 2
function pick(bool c, uint32 x) external { tag = c ? x : tag; }
function choose(uint32 x, uint32 y) external { if (flag) tag = x; else tag = y; }
```

`solc` writes both as a `switch` whose case 0 is the `false` branch: on the argument in `pick`, on the
byte of `flag` in `choose`. On that branch the value is known to be 0, and slot 0 must stay slot 0.
The controls exchange the branches.
-/

namespace RatsolTest.VC.Ternary

open Ratsol.Abi Ratsol.Spec

def ternary : EvmYul.Yul.Ast.YulContract := yul_runtime% "object \"T\" {
  code { }
  object \"T_deployed\" {
    code {
      {
        mstore(64, memoryguard(128))
        if iszero(lt(calldatasize(), 4))
        {
          switch shr(224, calldataload(0))
          case 0x01020304 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
            let c := calldataload(4)
            if iszero(eq(c, iszero(iszero(c)))) { revert(0, 0) }
            let x := calldataload(36)
            if iszero(eq(x, and(x, 0xffffffff))) { revert(0, 0) }
            let v := 0
            switch c
            case 0 { v := and(sload(0), 0xffffffff) }
            default { v := x }
            sstore(0, or(and(sload(0), not(0xffffffff)), and(v, 0xffffffff)))
            return(0, 0)
          }
          case 0x05060708 {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
            let x := calldataload(4)
            if iszero(eq(x, and(x, 0xffffffff))) { revert(0, 0) }
            let y := calldataload(36)
            if iszero(eq(y, and(y, 0xffffffff))) { revert(0, 0) }
            switch and(sload(2), 0xff)
            case 0 { sstore(0, or(and(sload(0), not(0xffffffff)), y)) }
            default { sstore(0, or(and(sload(0), not(0xffffffff)), x)) }
            return(0, 0)
          }
        }
        revert(0, 0)
      }
    }
  }
}"

def iface : Interface :=
  { contract := "T"
    vars := [⟨"tag", .uint 32⟩, ⟨"b", .fixedBytes 1⟩, ⟨"total", .uint 256⟩, ⟨"flag", .bool⟩]
    selectors := [("pick(bool,uint32)", 0x01020304), ("choose(uint32,uint32)", 0x05060708)]
    unselected := [] }

theorem ternary_meets : Meets iface ternary "spec T {
    function pick(bool c, uint32 x) {
      reverts_if msg.value != 0;
      ensures tag == (c ? x : old(tag));
      ensures b == old(b) && total == old(total) && flag == old(flag); }
    function choose(uint32 x, uint32 y) {
      reverts_if msg.value != 0;
      ensures tag == (old(flag) ? x : y);
      ensures b == old(b) && total == old(total) && flag == old(flag); } }" := by
  vc_meets

#assert_proved ternary_meets

/--
pick(bool,uint32): when reverts_if does not hold, the call must end normally and ensures must hold; 2 goals left open:
-/
#guard_msgs (substring := true) in
example : Meets iface ternary "spec T {
    function pick(bool c, uint32 x) {
      reverts_if msg.value != 0;
      ensures tag == (c ? old(tag) : x); }
    function choose(uint32 x, uint32 y) {
      reverts_if msg.value != 0; } }" := by
  vc_meets

/--
choose(uint32,uint32): when reverts_if does not hold, the call must end normally and ensures must hold; 2 goals left open:
-/
#guard_msgs (substring := true) in
example : Meets iface ternary "spec T {
    function pick(bool c, uint32 x) {
      reverts_if msg.value != 0; }
    function choose(uint32 x, uint32 y) {
      reverts_if msg.value != 0;
      ensures tag == (old(flag) ? y : x); } }" := by
  vc_meets

end RatsolTest.VC.Ternary
