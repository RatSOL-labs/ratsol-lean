import RatsolTest.Owner.Code
import RatsolTest.Spec.DeploymentEstablishes
import RatsolTest.Vault.Spec
import Ratsol.Axioms
import Ratsol.VC.Deployment

/-!
# `vc_deployment` tests

`vc_deployment` proves that a deployment establishes the invariant. Vault's, Tally's and Token's own
specifications are proved in their `Constructor.lean`. Here:

- small creation codes in the shape of `solc`'s output (`Spec/DeploymentEstablishes.lean`): one that
  rejects a value, one that accepts any, one that branches on the caller, and two that write an
  entry of a mapping, the deployer's or a fixed address's;
- creation codes that read constructor arguments: two of them, one that is not used, arguments
  copied elsewhere than to the usual start of the free memory, a `bytes4` and a `bytes32`, and an
  `int24` and an `int256`, whose words are not both their values, and a struct, which is put together in
  memory while the arguments are read;
- a creation code that writes four fields of one slot, from arguments and constants;
- creation codes that write entries of a mapping with the arguments in memory: one entry, two that
  may be the same, and one in each of two mappings;
- a creation code that emits an event between two of its writes;
- Owner's constructor, compiled by `solc`, with an invariant about the slot it writes;
- controls: an invariant that is false after the deployment, by the storage or by a ghost variable's
  initial value, and creation code that does not end, are reported open, by part of the statement;
- the errors: a constructor parameter that is not a value, output that cannot be read or depends on a
  local variable, a specification that does not check, and another goal;
- the JSON report, for a proof, an open goal, an error and a timeout.
-/

namespace RatsolTest.VC.Deployment

open Ratsol.Spec
open RatsolTest.Spec.DeploymentEstablishes

/-! ## Deployments that establish the invariant -/

theorem storesFive_deploys :
    DeploymentEstablishes iface [] storesFive creation runtime text := by
  vc_deployment

#assert_proved storesFive_deploys

/-- A payable constructor: any value is accepted. -/
def payable : String := object "sstore(0, 5)"

example : DeploymentEstablishes iface [] payable creation runtime text := by
  vc_deployment

/-- Two ways to 5, by the caller; the second reads back what it wrote. -/
def branches : String :=
  object "switch gt(caller(), 7) case 0 { sstore(0, 5) }
    default { sstore(0, 4) sstore(0, add(sload(0), 1)) }"

example : DeploymentEstablishes iface [] branches creation runtime text := by
  vc_deployment

-- without an invariant, only the end of the deployment is left to prove
example : DeploymentEstablishes iface [] storesFour creation runtime
    "spec C { function f() { } }" := by
  vc_deployment

def ledgerIface : Interface :=
  { contract := "C"
    vars := [⟨"m", .mapping .address (.uint 256)⟩, ⟨"t", .uint 256⟩]
    selectors := [("f()", 7)]
    unselected := [] }

/-- Gives the deployer 7 of a supply `t` of 7, then returns the runtime object. -/
def mints : String :=
  object "mstore(64, memoryguard(128)) if callvalue() { revert(0, 0) } sstore(1, 7)
    mstore(0, caller()) mstore(32, 0) sstore(keccak256(0, 64), 7)
    let s := datasize(\"C_deployed\") let p := mload(64)
    codecopy(p, dataoffset(\"C_deployed\"), s) return(p, s)"

theorem mints_deploys : DeploymentEstablishes ledgerIface [] mints creation runtime
    "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

#assert_proved mints_deploys

/-- Gives a fixed address the supply: what is left to prove about the storage has no variable, and
is still not decided by adding up every address's entry. -/
def mintsFixed : String :=
  object "mstore(64, 128) sstore(1, 7) mstore(0, 1) mstore(32, 0) sstore(keccak256(0, 64), 7)"

theorem mintsFixed_deploys : DeploymentEstablishes ledgerIface [] mintsFixed creation runtime
    "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

#assert_proved mintsFixed_deploys

/-! ### Constructor arguments -/

/-- A constructor that is given arguments and does not read them. -/
example : DeploymentEstablishes iface [.uint 256] storesFive creation runtime text := by
  vc_deployment

def pairIface : Interface :=
  { contract := "C", vars := [⟨"low", .uint 256⟩, ⟨"high", .uint 256⟩], selectors := [("f()", 7)], unselected := [] }

/-- `solc`'s steps for `constructor(uint256 x, uint256 y)`, with the free memory starting at `start`:
copies the arguments, rejects ones that are too short, runs `body` on `x` and `y`, then returns the
runtime object from the new free memory pointer. -/
def withPair (start : Nat) (body : String) : String :=
  object s!"let p := memoryguard({start}) if callvalue() \{ revert(0, 0) }
    let programSize := datasize(\"C\") let argSize := sub(codesize(), programSize)
    let newFreePtr := add(p, and(add(argSize, 31), not(31)))
    if or(gt(newFreePtr, sub(shl(64, 1), 1)), lt(newFreePtr, p)) \{ revert(0, 0) }
    mstore(64, newFreePtr) codecopy(p, programSize, argSize)
    if slt(sub(add(p, argSize), p), 64) \{ revert(0, 0) }
    let x := mload(p) let y := mload(add(p, 32)) {body}
    let q := mload(64) let s := datasize(\"C_deployed\")
    codecopy(q, dataoffset(\"C_deployed\"), s) return(q, s)"

/-- Stores the smaller argument first. -/
def ordersPair : String :=
  withPair 128 "switch gt(x, y) case 0 { sstore(0, x) sstore(1, y) }
    default { sstore(0, y) sstore(1, x) }"

-- two paths, each to the end of the code
set_option maxHeartbeats 1000000 in
theorem ordersPair_deploys :
    DeploymentEstablishes pairIface [.uint 256, .uint 256] ordersPair creation runtime
      "spec C { invariant low <= high; function f() { } }" := by
  vc_deployment

#assert_proved ordersPair_deploys

/-- Rejects arguments in the wrong order. The arguments are copied to 192, past two zero words. -/
def requiresOrder : String :=
  withPair 192 "if gt(x, y) { revert(0, 0) } sstore(0, x) sstore(1, y)"

theorem requiresOrder_deploys :
    DeploymentEstablishes pairIface [.uint 256, .uint 256] requiresOrder creation runtime
      "spec C { invariant low <= high; function f() { } }" := by
  vc_deployment

#assert_proved requiresOrder_deploys

def tagIface : Interface :=
  { contract := "C"
    vars := [⟨"tag", .fixedBytes 4⟩, ⟨"hash", .fixedBytes 32⟩, ⟨"tag2", .fixedBytes 4⟩,
    ⟨"hash2", .fixedBytes 32⟩]
    selectors := [("f()", 7)]
    unselected := [] }

/-- `solc`'s check that `x` is a `bytes4`, then `body`, for `constructor(bytes4 x, bytes32 y)`. -/
def withTag (body : String) : String :=
  withPair 128 s!"if iszero(eq(x, and(x, shl(224, 0xffffffff)))) \{ revert(0, 0) } {body}"

/-- Stores each argument in two slots: the `bytes4` from the high end of its word to the low end of a
slot, the `bytes32` as it is. -/
def storesTag : String :=
  withTag "sstore(0, shr(224, x)) sstore(1, y) sstore(2, shr(224, x)) sstore(3, y)"

set_option maxHeartbeats 1000000 in
theorem storesTag_deploys :
    DeploymentEstablishes tagIface [.fixedBytes 4, .fixedBytes 32] storesTag creation runtime
      "spec C { invariant tag == tag2 && hash == hash2; function f() { } }" := by
  vc_deployment

#assert_proved storesTag_deploys

def tickIface : Interface :=
  { contract := "C"
    vars := [⟨"tick", .int 24⟩, ⟨"pnl", .int 256⟩, ⟨"pnl2", .int 256⟩]
    selectors := [("f()", 7)]
    unselected := [] }

/-- `solc`'s check that `x` is an `int24`, then both arguments stored, the first in the low bytes of
its slot, for `constructor(int24 x, int256 y)`. -/
def storesTick : String :=
  withPair 128 "if iszero(eq(x, signextend(2, x))) { revert(0, 0) }
    if sgt(x, 0) { revert(0, 0) }
    sstore(0, and(x, 0xffffff)) sstore(1, y) sstore(2, y)"

set_option maxHeartbeats 1000000 in
theorem storesTick_deploys :
    DeploymentEstablishes tickIface [.int 24, .int 256] storesTick creation runtime
      "spec C { invariant tick <= 0 && pnl == pnl2; function f() { } }" := by
  vc_deployment

#assert_proved storesTick_deploys

/-- `solc`'s steps for `constructor(Pair memory pair)`: memory is allocated for the struct before its
members are read, and each is written there before the next one is read. -/
def storesStruct : String :=
  object "let p := memoryguard(128) if callvalue() { revert(0, 0) }
    let programSize := datasize(\"C\") let argSize := sub(codesize(), programSize)
    mstore(64, add(p, and(add(argSize, 31), not(31)))) codecopy(p, programSize, argSize)
    let pair := mload(64) mstore(64, add(pair, 64))
    let x := mload(p) mstore(pair, x)
    let y := mload(add(p, 32)) mstore(add(pair, 32), y)
    if gt(x, y) { revert(0, 0) } sstore(0, x) sstore(1, y)
    let q := mload(64) let s := datasize(\"C_deployed\")
    codecopy(q, dataoffset(\"C_deployed\"), s) return(q, s)"

theorem storesStruct_deploys :
    DeploymentEstablishes pairIface [.uint 256, .uint 256] storesStruct creation runtime
      "spec C { invariant low <= high; function f() { } }" := by
  vc_deployment

#assert_proved storesStruct_deploys

/-- Stores the arguments as they come. -/
def storesPair : String := withPair 128 "sstore(0, x) sstore(1, y)"

/-- `body` with the arguments `x`, an address, and `y`, after `solc`'s check that the address is
clean. -/
def withHolder (body : String) : String :=
  withPair 128 ("if iszero(eq(x, and(x, sub(shl(160, 1), 1)))) { revert(0, 0) } " ++ body)

/-- Gives the address `x` the supply `y`: the slot of its entry is computed while the arguments are
in memory. -/
def mintsTo : String :=
  withHolder "sstore(1, y) mstore(0, x) mstore(32, 0) sstore(keccak256(0, 64), y)"

theorem mintsTo_deploys :
    DeploymentEstablishes ledgerIface [.address, .uint 256] mintsTo creation runtime
      "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

#assert_proved mintsTo_deploys

/-- Gives the address `x` the amount `y`, then the deployer 7 more by `second`, of a supply of
`y + 7`. The two may be the same address. -/
def mintsTwice (second : String) : String :=
  withHolder s!"let s := add(y, 7) if gt(y, s) \{ revert(0, 0) } sstore(1, s)
    mstore(0, x) mstore(32, 0) sstore(keccak256(0, 64), y)
    mstore(0, caller()) mstore(32, 0) let slot := keccak256(0, 64) sstore(slot, {second})"

-- the free memory pointer, the arguments and two entries, one of them read back
set_option maxHeartbeats 1000000 in
theorem mintsTwice_deploys :
    DeploymentEstablishes ledgerIface [.address, .uint 256] (mintsTwice "add(sload(slot), 7)")
      creation runtime "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

#assert_proved mintsTwice_deploys

def sharesIface : Interface :=
  { contract := "C"
    vars := [⟨"m", .mapping .address (.uint 256)⟩, ⟨"n", .mapping .address (.uint 256)⟩,
    ⟨"t", .uint 256⟩]
    selectors := [("f()", 7)]
    unselected := [] }

/-- Gives the address `x` the supply `y` in one mapping, and the deployer in another. -/
def mintsBoth : String :=
  withHolder "sstore(2, y) mstore(0, x) mstore(32, 0) sstore(keccak256(0, 64), y)
    mstore(0, caller()) mstore(32, 1) sstore(keccak256(0, 64), y)"

-- two sums, each over three writes
set_option maxHeartbeats 1000000 in
theorem mintsBoth_deploys :
    DeploymentEstablishes sharesIface [.address, .uint 256] mintsBoth creation runtime
      "spec C { invariant sum(m) == t; invariant sum(n) == t; function f() { } }" := by
  vc_deployment

#assert_proved mintsBoth_deploys

/-- Emits an event with three topics and one word of data, as OpenZeppelin's `_mint` does, between the
write of the supply and the write of the entry: the event's data follows the arguments in memory. -/
def mintsWithEvent : String :=
  withHolder "sstore(1, y) let d := mload(64) mstore(d, y) log3(d, 32, 7, 0, x)
    mstore(0, x) mstore(32, 0) sstore(keccak256(0, 64), y)"

theorem mintsWithEvent_deploys :
    DeploymentEstablishes ledgerIface [.address, .uint 256] mintsWithEvent creation runtime
      "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

#assert_proved mintsWithEvent_deploys

def scheduleIface : Interface :=
  { contract := "C"
    vars := [⟨"start", .uint 64⟩, ⟨"stop", .uint 64⟩, ⟨"fee", .uint 8⟩, ⟨"active", .bool⟩]
    selectors := [("f()", 7)]
    unselected := [] }

/-- `solc`'s checks that `x` is a `uint64` and `y` a `uint8`, then one write of slot 0: `x`, the
checked sum `x + 100`, `y` or a constant by `fee`, and `true`. The bits of the constants lie between
and above those of the arguments. -/
def packsSchedule (fee : String) : String :=
  withPair 128 s!"if iszero(eq(x, and(x, 0xffffffffffffffff))) \{ revert(0, 0) }
    if iszero(eq(y, and(y, 0xff))) \{ revert(0, 0) }
    let stop := add(x, 100) if gt(stop, 0xffffffffffffffff) \{ revert(0, 0) }
    let w := or(and(shl(64, stop), shl(64, 0xffffffffffffffff)), x)
    {fee} sstore(0, or(w, shl(136, 1)))"

-- two paths, with four fields in one word
set_option maxHeartbeats 1000000 in
theorem packsSchedule_deploys :
    DeploymentEstablishes scheduleIface [.uint 64, .uint 8]
      (packsSchedule "switch lt(y, 10) case 0 { w := or(w, shl(128, 10)) }
        default { w := or(w, shl(128, y)) }") creation runtime
      "spec C { invariant start < stop && fee <= 10 && active; function f() { } }" := by
  vc_deployment

#assert_proved packsSchedule_deploys

/-! ### Owner -/

/-- Owner's state, with slot 0 read as a whole word rather than as the address in it. -/
def ownerSlotIface : Interface :=
  { contract := "Owner"
    vars := [⟨"slot0", .uint 256⟩]
    selectors := [("owner()", 0x8da5cb5b)]
    unselected := [] }

/-- Owner's constructor stores the deployer's address and leaves the upper bits of the slot 0. -/
theorem owner_deploys :
    DeploymentEstablishes ownerSlotIface [] RatsolTest.Owner.ownerYul
      RatsolTest.Owner.ownerCreationBytes RatsolTest.Owner.ownerRuntimeBytes
      "spec Owner { invariant slot0 <= type(uint160).max; function owner() { } }" := by
  vc_deployment

#assert_proved owner_deploys

/-! ## Controls -/

/--
error: vc_deployment: could not prove that the deployment establishes the invariant.

a deployment that ends normally must leave the invariant true; 1 goal left open:
caller : EvmYul.AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
⊢ False
-/
#guard_msgs in
example : DeploymentEstablishes iface [] storesFour creation runtime text := by
  vc_deployment

-- the balances start at 0, and `deposited` does not
/--
error: vc_deployment: could not prove that the deployment establishes the invariant.

a deployment that ends normally must leave the invariant true; 1 goal left open:
hinj : Ratsol.Layout.MappingSlotsInjective 1
caller : EvmYul.AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
vc_0 : value = 0
⊢ False
-/
#guard_msgs in
example : DeploymentEstablishes RatsolTest.Vault.interface [] RatsolTest.Vault.vaultYul
    RatsolTest.Vault.vaultCreationBytes RatsolTest.Vault.vaultRuntimeBytes "spec Vault {
      ghost uint256 deposited = 1;
      invariant sum(balances) == deposited;
      function deposit() { }
      function withdraw(uint256 amount) { }
      function balances(address a) returns (uint256) { } }" := by
  vc_deployment

-- the sum is 7, not twice the supply
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : DeploymentEstablishes ledgerIface [] mints creation runtime
    "spec C { invariant sum(m) == 2 * t; function f() { } }" := by
  vc_deployment

-- the same on a storage with no variable in it
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : DeploymentEstablishes ledgerIface [] mintsFixed creation runtime
    "spec C { invariant sum(m) == 2 * t; function f() { } }" := by
  vc_deployment

-- the arguments may come in any order: the goal left open is about them
/--
error: vc_deployment: could not prove that the deployment establishes the invariant.

a deployment that ends normally must leave the invariant true; 1 goal left open:
caller : EvmYul.AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
arg0 : ℕ
harg0 : arg0 < 2 ^ 256
arg1 : ℕ
harg1 : arg1 < 2 ^ 256
vc_0 : value = 0
⊢ arg0 ≤ arg1
-/
#guard_msgs in
example : DeploymentEstablishes pairIface [.uint 256, .uint 256] storesPair creation runtime
    "spec C { invariant low <= high; function f() { } }" := by
  vc_deployment

-- slot 2 is not written: it equals slot 0 only if the argument is 0
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 1000000 in
example : DeploymentEstablishes tagIface [.fixedBytes 4, .fixedBytes 32]
    (withTag "sstore(0, shr(224, x))") creation runtime
    "spec C { invariant tag == tag2; function f() { } }" := by
  vc_deployment

-- the holder has the supply, not twice the supply
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : DeploymentEstablishes ledgerIface [.address, .uint 256] mintsTo creation runtime
    "spec C { invariant sum(m) == 2 * t; function f() { } }" := by
  vc_deployment

-- the second entry replaces the first when the deployer is the holder
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 1000000 in
example : DeploymentEstablishes ledgerIface [.address, .uint 256] (mintsTwice "7") creation runtime
    "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

-- the fee is not limited to 10
/--
a deployment that ends normally must leave the invariant true; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 1000000 in
example : DeploymentEstablishes scheduleIface [.uint 64, .uint 8]
    (packsSchedule "w := or(w, shl(128, y))") creation runtime
    "spec C { invariant start < stop && fee <= 10 && active; function f() { } }" := by
  vc_deployment

/--
every deployment must end normally or revert; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : DeploymentEstablishes iface [] loops creation runtime text := by
  vc_deployment

-- the bytes the code reads, with the arguments, are a variable in a goal about the execution
/--
harg0 : arg0 < 2 ^ 256
codeBytes : ByteArray
-/
#guard_msgs (substring := true) in
example : DeploymentEstablishes iface [.uint 256] loops creation runtime text := by
  vc_deployment

/-! ## Errors -/

/--
error: vc_deployment: a constructor's parameter must have a supported value type:
  Ratsol.Abi.SolType.address.mapping (Ratsol.Abi.SolType.uint 256)
-/
#guard_msgs in
example : DeploymentEstablishes iface [.uint 256, .mapping .address (.uint 256)] storesFive creation
    runtime text := by
  vc_deployment

/--
error: vc_deployment: the constructor's parameters are not a list of types:
  params
-/
#guard_msgs in
example (params : List Ratsol.Abi.SolType) :
    DeploymentEstablishes iface params storesFive creation runtime text := by
  vc_deployment

/--
error: vc_deployment: the runtime bytecode is not at the end of the creation bytecode
-/
#guard_msgs in
example : DeploymentEstablishes iface [] storesFive creation ⟨#[1]⟩ text := by
  vc_deployment

/--
error: yul_creation%: line 1, column 7: expected a name in quotes, found the end of the input
-/
#guard_msgs in
example : DeploymentEstablishes iface [] "object" creation runtime text := by
  vc_deployment

/--
error: solc's output must not depend on local variables:
  yul
-/
#guard_msgs in
example (yul : String) : DeploymentEstablishes iface [] yul creation runtime text := by
  vc_deployment

/--
error: the specification does not check against the interface: line 1, column 6: this specification is for 'D', but the contract is 'C'
-/
#guard_msgs in
example : DeploymentEstablishes iface [] storesFive creation runtime "spec D { }" := by
  vc_deployment

/--
error: the goal is not `DeploymentEstablishes interface params yul creation runtime text`:
  True
-/
#guard_msgs in
example : True := by
  vc_deployment

/-! ## The JSON report -/

/-- info: {"error":null,"open":[],"ratsol":"deployment","status":"proved"} -/
#guard_msgs in
set_option ratsol.vc.jsonReport true in
example : DeploymentEstablishes iface [] storesFive creation runtime text := by
  vc_deployment

/--
info: {"error":null,"open":[{"goals":["caller : EvmYul.AccountAddress\nvalue : ℕ\nhvalue : value < 2 ^ 256\n⊢ False"],"requirement":"a deployment that ends normally must leave the invariant true"}],"ratsol":"deployment","status":"open"}
-/
#guard_msgs (info, drop error) in
set_option ratsol.vc.jsonReport true in
example : DeploymentEstablishes iface [] storesFour creation runtime text := by
  vc_deployment

/--
info: {"error":"vc_deployment: the runtime bytecode is not at the end of the creation bytecode","open":[],"ratsol":"deployment","status":"open"}
-/
#guard_msgs (info, drop error) in
set_option ratsol.vc.jsonReport true in
example : DeploymentEstablishes iface [] storesFive creation ⟨#[1]⟩ text := by
  vc_deployment

-- a proof that runs out of heartbeats is reported too
/-- "ratsol":"deployment","status":"open" -/
#guard_msgs (info, drop error, substring := true) in
set_option ratsol.vc.jsonReport true in
set_option maxHeartbeats 2000 in
example : DeploymentEstablishes ledgerIface [] mints creation runtime
    "spec C { invariant sum(m) == t; function f() { } }" := by
  vc_deployment

-- the other goals stay
example : DeploymentEstablishes iface [] storesFive creation runtime text ∧ True := by
  constructor
  vc_deployment
  trivial

end RatsolTest.VC.Deployment
