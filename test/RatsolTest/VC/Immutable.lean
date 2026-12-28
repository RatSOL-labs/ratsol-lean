import Ratsol.Axioms
import Ratsol.VC.Deployment
import Ratsol.VC.Meets
import Ratsol.Yul.Elab

/-!
# Immutables and the contract's address

A contract in the shape of `solc`'s output for

```
address private immutable __self = address(this);  // 3
uint128 immutable cap;                              // 5
int24 immutable tick;                               // 7
bytes4 immutable tag;                               // 9
bool immutable open;                                // 11
uint256 total;                                      // slot 0
constructor(uint128 c) { cap = c; tick = -5; tag = 0x01020304; open = true; }
```

with functions that read each immutable. The theorems hold for every address and all values of the
immutables, and the deployment theorem is about the values the constructor sets. Controls: a wrong
clause, an invariant the constructor does not establish, and the check on the address without the
invariant that says what `__self` is.
-/

namespace RatsolTest.VC.Immutable

open Ratsol.Abi Ratsol.Spec

def iface : Interface where
  contract := "I"
  vars := [⟨"total", .uint 256⟩]
  selectors := [("add(uint256)", 0x01020304), ("tick()", 0x05060708), ("tag()", 0x090a0b0c)]
  unselected := []
  immutables := [⟨"__self", .address, 3⟩, ⟨"cap", .uint 128, 5⟩, ⟨"tick", .int 24, 7⟩,
    ⟨"tag", .fixedBytes 4, 9⟩, ⟨"open", .bool, 11⟩]
  ownAddress := true

def runtimeObject : String := "object \"I_deployed\" {
    code {
      {
        mstore(64, memoryguard(128))
        if iszero(lt(calldatasize(), 4))
        {
          if callvalue() { revert(0, 0) }
          switch shr(224, calldataload(0))
          case 0x01020304 {
            if slt(add(calldatasize(), not(3)), 32) { revert(0, 0) }
            let x := calldataload(4)
            if iszero(eq(and(loadimmutable(\"3\"), sub(shl(160, 1), 1)), address())) { revert(0, 0) }
            if iszero(loadimmutable(\"11\")) { revert(0, 0) }
            if gt(x, and(loadimmutable(\"5\"), 0xffffffffffffffffffffffffffffffff)) { revert(0, 0) }
            sstore(0, x)
            return(0, 0)
          }
          case 0x05060708 {
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(128, signextend(2, loadimmutable(\"7\")))
            return(128, 32)
          }
          case 0x090a0b0c {
            if slt(add(calldatasize(), not(3)), 0) { revert(0, 0) }
            mstore(128, and(loadimmutable(\"9\"), shl(224, 0xffffffff)))
            return(128, 32)
          }
        }
        revert(0, 0)
      }
    }
  }"

def yul : String := "object \"I\" {
  code {
    {
      let p := memoryguard(384)
      mstore(64, p)
      if callvalue() { revert(0, 0) }
      let size := datasize(\"I\")
      let n := sub(codesize(), size)
      codecopy(p, size, n)
      if slt(n, 32) { revert(0, 0) }
      let c := mload(p)
      if iszero(eq(c, and(c, 0xffffffffffffffffffffffffffffffff))) { revert(0, 0) }
      mstore(128, address())
      mstore(160, c)
      mstore(192, not(4))
      mstore(224, shl(224, 0x01020304))
      mstore(256, 1)
      let q := mload(64)
      codecopy(q, dataoffset(\"I_deployed\"), datasize(\"I_deployed\"))
      setimmutable(q, \"3\", mload(128))
      setimmutable(q, \"5\", mload(160))
      setimmutable(q, \"7\", mload(192))
      setimmutable(q, \"9\", mload(224))
      setimmutable(q, \"11\", mload(256))
      return(q, datasize(\"I_deployed\"))
    }
  }
  " ++ runtimeObject ++ "
}"

def code : EvmYul.Yul.Ast.YulContract := yul_runtime% yul

/-- The rest of the specification, after `add`. -/
def getters : String := "
    function tick() returns (int24) { reverts_if msg.value != 0; ensures result == tick; }
    function tag() returns (bytes4) { reverts_if msg.value != 0; ensures result == tag; } }"

/-- `add` reverts unless `x` is at most the cap: `__self` is no reason to revert, by the invariant. -/
def text : String := "spec I {
    invariant __self == address(this);
    invariant open && tick < 0;
    invariant total <= cap;
    function add(uint256 x) {
      reverts_if msg.value != 0;
      reverts_if x > cap;
      ensures total == x; }" ++ getters

set_option maxHeartbeats 1000000 in
theorem immutable_meets : Meets iface code text := by
  vc_meets

#assert_proved immutable_meets

set_option maxHeartbeats 1000000 in
-- without the invariant about `__self`, the call may revert for another reason
/--
add(uint256): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets iface code ("spec I {
    invariant open;
    function add(uint256 x) {
      reverts_if msg.value != 0;
      reverts_if x > cap;
      ensures total == x; }" ++ getters) := by
  vc_meets

set_option maxHeartbeats 1000000 in
-- the same reason, given with the names in the clause
example : Meets iface code ("spec I {
    function add(uint256 x) {
      reverts_if msg.value != 0;
      reverts_if __self != address(this) || !open || x > cap;
      ensures total == x; }" ++ getters) := by
  vc_meets

/-! ## The deployment -/

def runtime : ByteArray := ⟨#[0xaa, 0xbb]⟩
def creation : ByteArray := ⟨#[1, 2, 3, 0xaa, 0xbb]⟩

theorem immutable_deploys :
    DeploymentEstablishes iface [.uint 128] yul creation runtime text := by
  vc_deployment

#assert_proved immutable_deploys

-- the constructor takes any cap, 0 too
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : DeploymentEstablishes iface [.uint 128] yul creation runtime ("spec I {
    invariant cap > 0;
    function add(uint256 x) { }" ++ getters) := by
  vc_deployment

end RatsolTest.VC.Immutable
