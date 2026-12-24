import RatsolTest.Owner.VC
import Ratsol.VC.Meets

/-!
# `meets_goals` tests

On Owner, `meets_goals` gives one goal per function, tagged with its signature and stated as the
specification's statement: the proofs of the statements written out in `Owner/Spec.lean` close them.
A specification that does not check, and a goal that is not `Meets`, are errors.

`vc_meets` itself is tested on the examples: `owner_meets`, `vault_meets`, `tally_meets`,
`token_meets` and `range_meets` and the reports on their mutants, in `<Example>/VC.lean`. Here: that
the other goals stay; specifications of Owner with clauses that decide
a half by themselves (`requires false`, no `reverts_if`, `reverts_if true`), with a parameter
whose name the proof uses for the call, and with a ghost variable and an invariant; and, when the proof of a function runs out of heartbeats,
that the report says so and names the functions that were not tried.
-/

namespace RatsolTest.VC

open Ratsol.Spec RatsolTest.Owner

-- one goal per function, in the order of the specification, each the function's statement
example : Meets interface ownerCode ownerSpec := by
  meets_goals
  case «setOwner(address)» => exact setOwnerAuto
  case «owner()» => exact ownerGetterAuto

-- the goal of `owner()`, as `meets_goals` states it
/--
trace: case «owner()»
⊢ ∀ (σ : EvmYul.Storage) (caller : EvmYul.AccountAddress) (value : EvmYul.UInt256),
    (¬↑value.toNat = 0 → Ratsol.Yul.callReverted (call ownerCode σ caller value 2376452955 []) = true) ∧
      (¬¬↑value.toNat = 0 →
        ∃ σ',
          Ratsol.Yul.storageAfter (call ownerCode σ caller value 2376452955 []) = some σ' ∧
            ∃ res < 2 ^ 160,
              Ratsol.Yul.returnData (call ownerCode σ caller value 2376452955 []) =
                  some (EvmYul.UInt256.ofNat res).toByteArray ∧
                ↑res = ↑({ slot := 0, offset := 0, size := 20 }.get (slotWord σ' (EvmYul.UInt256.ofNat 0))) ∧
                  ↑({ slot := 0, offset := 0, size := 20 }.get (slotWord σ' (EvmYul.UInt256.ofNat 0))) =
                    ↑({ slot := 0, offset := 0, size := 20 }.get (slotWord σ (EvmYul.UInt256.ofNat 0))))
-/
#guard_msgs in
example : Meets interface ownerCode ownerSpec := by
  meets_goals
  case «setOwner(address)» => exact setOwnerAuto
  trace_state
  exact ownerGetterAuto

/--
error: the specification does not check against the interface: line 1, column 6: this specification is for 'Other', but the contract is 'Owner'
-/
#guard_msgs in
example : Meets interface ownerCode "spec Other { }" := by
  meets_goals

/--
error: the specification does not check against the interface: line 1, column 6: the function owner() has no specification
-/
#guard_msgs in
example : Meets interface ownerCode
    "spec Owner { function setOwner(address a) { reverts_if msg.value != 0; } }" := by
  meets_goals

/--
error: the interface and the specification must not depend on local variables:
  checkText interface t
-/
#guard_msgs in
example (t : String) : Meets interface ownerCode t := by
  meets_goals

-- the other goals stay
example : Meets interface ownerCode ownerSpec ∧ True := by
  refine ⟨?_, ?_⟩
  meets_goals
  case «setOwner(address)» => exact setOwnerAuto
  case «owner()» => exact ownerGetterAuto
  trivial

/--
error: the goal is not `Meets interface code text`:
  True
-/
#guard_msgs in
example : True := by
  meets_goals

-- the other goals stay
example : Meets interface ownerCode ownerSpec ∧ True := by
  refine ⟨?_, ?_⟩
  vc_meets
  trivial

-- `requires false`: nothing to prove for `setOwner`
example : Meets interface ownerCode "spec Owner {
    function setOwner(address newOwner) { requires false; }
    function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; } }" := by
  vc_meets

-- a parameter named `value`, like `msg.value` in the proof: it is renamed `arg0`
example : Meets interface ownerCode "spec Owner {
    function setOwner(address value) {
      reverts_if msg.value != 0 || msg.sender != owner; ensures owner == value; }
    function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; } }" := by
  vc_meets

-- no `reverts_if`: `owner()` must never revert, but it does when `msg.value ≠ 0`
/--
owner(): when reverts_if does not hold, the call must end normally, return a value of type address and ensures must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets interface ownerCode "spec Owner {
    function setOwner(address newOwner) {
      reverts_if msg.value != 0 || msg.sender != owner; ensures owner == newOwner; }
    function owner() returns (address) { ensures result == owner; } }" := by
  vc_meets

-- `reverts_if true`: `owner()` must always revert; the success half has nothing to prove, so only
-- the revert half is reported
/--
error: vc_meets: could not prove that ownerCode meets the specification of Owner.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the arguments), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

owner(): when reverts_if holds, the call must revert; 1 goal left open:
σ : EvmYul.Storage
caller : EvmYul.AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
vc_0 : value = 0
⊢ False
-/
#guard_msgs in
example : Meets interface ownerCode "spec Owner {
    function setOwner(address newOwner) {
      reverts_if msg.value != 0 || msg.sender != owner; ensures owner == newOwner; }
    function owner() returns (address) { reverts_if true; } }" := by
  vc_meets

-- with the solver asked for but `Ratsol.VC.Solver` not imported, the goal stays open with that reason
/--
⊢ False
solver: the solver is not available (Ratsol.VC.Solver is not imported)
-/
#guard_msgs (substring := true) in
set_option ratsol.vc.solver true in
example : Meets interface ownerCode "spec Owner {
    function setOwner(address newOwner) {
      reverts_if msg.value != 0 || msg.sender != owner; ensures owner == newOwner; }
    function owner() returns (address) { reverts_if true; } }" := by
  vc_meets

-- A ghost variable that counts the changes of owner, and an invariant on it: the proof names the
-- ghost variable's value before the call `changes` and assumes the invariant as `hinvariant`, and
-- each call must keep the invariant, with `changes` updated by `setOwner` and kept by `owner()`.
example : Meets interface ownerCode "spec Owner {
    ghost uint256 changes = 0;
    invariant changes >= 0;
    function setOwner(address newOwner) {
      reverts_if msg.value != 0 || msg.sender != owner; ensures owner == newOwner;
      update changes = changes + 1; }
    function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; } }" := by
  vc_meets

-- an invariant that no state meets: nothing to prove for any function
example : Meets interface ownerCode "spec Owner {
    invariant owner != owner;
    function setOwner(address newOwner) { }
    function owner() returns (address) { } }" := by
  vc_meets

-- the same with `changes` decremented: `setOwner` does not keep the invariant when `changes = 0`
/--
error: vc_meets: could not prove that ownerCode meets the specification of Owner.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the ghost variables' values, the arguments), the invariant before the call (hinvariant), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

setOwner(address): when reverts_if does not hold, the call must end normally and ensures and the invariant must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
example : Meets interface ownerCode "spec Owner {
    ghost uint256 changes = 0;
    invariant changes >= 0;
    function setOwner(address newOwner) {
      reverts_if msg.value != 0 || msg.sender != owner; ensures owner == newOwner;
      update changes = changes - 1; }
    function owner() returns (address) { reverts_if msg.value != 0; ensures result == owner; } }" := by
  vc_meets

-- out of heartbeats in `setOwner`: the report gives the timeout and names `owner()` as not tried
/--
setOwner(address): the proof stopped with an error:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20000 in
example : Meets interface ownerCode ownerSpec := by
  vc_meets

/--
Not tried, for lack of heartbeats (see `maxHeartbeats`): owner().
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20000 in
example : Meets interface ownerCode ownerSpec := by
  vc_meets

end RatsolTest.VC
