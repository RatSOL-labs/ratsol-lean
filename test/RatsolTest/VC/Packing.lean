import Ratsol.Axioms
import Ratsol.VC.Meets
import Ratsol.Yul.Elab

/-!
# `vc_meets` on writes to several packed fields

One function, in the shape of `solc`'s output for

```
uint24 a; bytes1 b; uint40 c; bytes20 d; uint8 h; uint16 i;   // slot 0
bytes31 g; uint8 k;                                          // slot 1
function set(uint40 x, bytes1 y, uint8 z) external { c = x; b = y; h = z; k = z; }
```

It writes three fields of slot 0 with one `sstore`, not in the order of their places and with fields
that stay between them, then reads and writes slot 1. The control asks for a field that is not
written to change.
-/

namespace RatsolTest.VC.Packing

open Ratsol.Abi Ratsol.Spec

def packed : EvmYul.Yul.Ast.YulContract := yul_runtime% "object \"P\" {
  code { }
  object \"P_deployed\" {
    code {
      {
        mstore(64, memoryguard(128))
        if iszero(lt(calldatasize(), 4))
        {
          if eq(0x01020304, shr(224, calldataload(0)))
          {
            if callvalue() { revert(0, 0) }
            if slt(add(calldatasize(), not(3)), 96) { revert(0, 0) }
            let x := calldataload(4)
            if iszero(eq(x, and(x, 0xffffffffff))) { revert(0, 0) }
            let y := calldataload(36)
            if iszero(eq(y, and(y, shl(248, 255)))) { revert(0, 0) }
            let z := calldataload(68)
            if iszero(eq(z, and(z, 0xff))) { revert(0, 0) }
            let w := sload(0)
            sstore(0, or(or(and(shr(224, y), 0xff000000),
              or(and(w, not(or(shl(232, 255), 0xffffffffffff000000))),
                and(shl(32, x), 0xffffffffff00000000))), and(shl(232, z), shl(232, 255))))
            sstore(1, or(and(sload(1), sub(shl(248, 1), 1)), and(shl(248, z), shl(248, 255))))
            return(0, 0)
          }
        }
        revert(0, 0)
      }
    }
  }
}"

def iface : Interface :=
  { contract := "P"
    vars := [⟨"a", .uint 24⟩, ⟨"b", .fixedBytes 1⟩, ⟨"c", .uint 40⟩, ⟨"d", .fixedBytes 20⟩,
    ⟨"h", .uint 8⟩, ⟨"i", .uint 16⟩, ⟨"g", .fixedBytes 31⟩, ⟨"k", .uint 8⟩]
    selectors := [("set(uint40,bytes1,uint8)", 0x01020304)]
    unselected := [] }

theorem packed_meets : Meets iface packed "spec P {
    function set(uint40 x, bytes1 y, uint8 z) {
      reverts_if msg.value != 0;
      ensures c == x && b == y && h == z && k == z;
      ensures a == old(a) && d == old(d) && i == old(i) && g == old(g); } }" := by
  vc_meets

#assert_proved packed_meets

/--
set(uint40,bytes1,uint8): when reverts_if does not hold, the call must end normally and ensures must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets iface packed "spec P {
    function set(uint40 x, bytes1 y, uint8 z) {
      reverts_if msg.value != 0;
      ensures i == old(i) + 1; } }" := by
  vc_meets

end RatsolTest.VC.Packing
