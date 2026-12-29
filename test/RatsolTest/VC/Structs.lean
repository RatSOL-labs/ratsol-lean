import Ratsol.Axioms
import Ratsol.VC.Meets
import Ratsol.Yul.Elab

/-!
# `vc_meets` on a mapping to a struct

One function, in the shape of `solc`'s output for

```
struct Position { uint128 amount; uint128 debt; uint64 lastUpdate; }
mapping(address => uint256) counts;                 // slot 0
mapping(address => Position) positions;             // slot 1
function open(uint128 amount, uint64 time) external {
  positions[msg.sender].amount = amount;
  positions[msg.sender].lastUpdate = time;
}
```

It writes half of the first slot of the struct and the first 8 bytes of the second. The specification
also speaks of every other entry, and of the sum of the other mapping. The control asks for a member
that is not written to change.
-/

namespace RatsolTest.VC.Structs

open Ratsol.Abi Ratsol.Spec

def positions : EvmYul.Yul.Ast.YulContract := yul_runtime% "object \"P\" {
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
            if slt(add(calldatasize(), not(3)), 64) { revert(0, 0) }
            let amount := calldataload(4)
            if iszero(eq(amount, and(amount, 0xffffffffffffffffffffffffffffffff))) { revert(0, 0) }
            let time := calldataload(36)
            if iszero(eq(time, and(time, 0xffffffffffffffff))) { revert(0, 0) }
            mstore(0, caller())
            mstore(32, 1)
            let dataSlot := keccak256(0, 64)
            sstore(dataSlot, or(and(sload(dataSlot), not(0xffffffffffffffffffffffffffffffff)), amount))
            let next := add(dataSlot, 1)
            sstore(next, or(and(sload(next), not(0xffffffffffffffff)), time))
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
    vars := [⟨"counts", .mapping .address (.uint 256)⟩,
      ⟨"positions", .mapping .address (.struct "P.Position")⟩]
    structs := [⟨"P.Position", [⟨"amount", .uint 128⟩, ⟨"debt", .uint 128⟩, ⟨"lastUpdate", .uint 64⟩]⟩]
    selectors := [("open(uint128,uint64)", 0x01020304)]
    unselected := [] }

theorem positions_meets : Meets iface positions "spec P {
    invariant sum(counts) == 0;
    function open(uint128 amount, uint64 time) {
      reverts_if msg.value != 0;
      ensures positions[msg.sender].amount == amount;
      ensures positions[msg.sender].debt == old(positions[msg.sender].debt);
      ensures positions[msg.sender].lastUpdate == time;
      ensures forall (address a) a != msg.sender ==>
        positions[a].amount == old(positions[a].amount)
        && positions[a].lastUpdate == old(positions[a].lastUpdate); } }" := by
  vc_meets

#assert_proved positions_meets

/--
open(uint128,uint64): when reverts_if does not hold, the call must end normally and ensures must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets iface positions "spec P {
    function open(uint128 amount, uint64 time) {
      reverts_if msg.value != 0;
      ensures positions[msg.sender].debt == amount; } }" := by
  vc_meets

end RatsolTest.VC.Structs
