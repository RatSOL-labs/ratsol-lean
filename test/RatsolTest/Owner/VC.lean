import RatsolTest.Owner.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms
import Ratsol.Spec.Verified

/-!
# Owner example: the specification by symbolic execution

`ownerCode` meets `Owner.spec` by `vc_meets` alone (`owner_meets`): the tactic states the theorem of
each function from the specification and proves it by symbolic execution, with nothing written for
Owner. With `ownerCode_read`, it gives `owner_verified`: the Yul text `solc` produced, rather than
the code read from it, meets the specification (`Verified`), the statement `ratsol verify` proves. It
meets the specification without its `ensures` too (`owner_meets_without_ensures`): the getter must
still return an address.

The statements written out in `Spec.lean` are proved by symbolic execution too, in each direction of
each statement (`setOwnerAuto`, `ownerGetterAuto`), by `vc_prove` alone.

Control: on `OwnerBuggy`, which has no access check, `vc_meets` fails, and its report names
`setOwner(address)` and the path on which a call from a caller other than the owner is not reverted.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- `setOwner` reverts when `msg.value ≠ 0` or the caller is not the owner: the first half of
    `setOwnerStatement ownerCode`. -/
theorem setOwnerRevertsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (newOwner : Nat) (hn : newOwner < 2 ^ 160) :
    (value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ →
      callReverted (call ownerCode σ caller value selSetOwner [newOwner]) = true := by
  vc_prove

#assert_proved setOwnerRevertsAuto

/-- `setOwner` sets the owner when `msg.value = 0` and the caller is the owner: the second half of
    `setOwnerStatement ownerCode`. -/
theorem setOwnerSucceedsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (newOwner : Nat) (hn : newOwner < 2 ^ 160) :
    ¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ) →
      ∃ σ', storageAfter (call ownerCode σ caller value selSetOwner [newOwner]) = some σ' ∧
        (ownerIn σ' : Int) = newOwner := by
  vc_prove

#assert_proved setOwnerSucceedsAuto

/-- `setOwnerStatement ownerCode`, both halves by `vc_prove`. -/
theorem setOwnerAuto : setOwnerStatement ownerCode := fun σ caller value newOwner hn =>
  ⟨setOwnerRevertsAuto σ caller value newOwner hn, setOwnerSucceedsAuto σ caller value newOwner hn⟩

#assert_proved setOwnerAuto

/-- `owner()` reverts when `msg.value ≠ 0`: the first half of `ownerGetterStatement ownerCode`. -/
theorem ownerGetterRevertsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256) :
    (value.toNat : Int) ≠ 0 → callReverted (call ownerCode σ caller value selOwner []) = true := by
  vc_prove

#assert_proved ownerGetterRevertsAuto

/-- `owner()` returns the stored owner and keeps storage when `msg.value = 0`: the second half of
    `ownerGetterStatement ownerCode`. -/
theorem ownerGetterSucceedsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256) :
    ¬(value.toNat : Int) ≠ 0 →
      let r := call ownerCode σ caller value selOwner []
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 160 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = ownerIn σ' ∧ (ownerIn σ' : Int) = ownerIn σ := by
  vc_prove

#assert_proved ownerGetterSucceedsAuto

/-- `ownerGetterStatement ownerCode`, both halves by `vc_prove`. -/
theorem ownerGetterAuto : ownerGetterStatement ownerCode := fun σ caller value =>
  ⟨ownerGetterRevertsAuto σ caller value, ownerGetterSucceedsAuto σ caller value⟩

#assert_proved ownerGetterAuto

/-- `ownerCode` meets `Owner.spec`. -/
theorem owner_meets : Meets interface ownerCode ownerSpec := by
  vc_meets

#assert_proved owner_meets

/-- The Yul text `ownerYul` meets `Owner.spec`: the statement `ratsol verify` proves. -/
theorem owner_verified : Verified interface ownerYul ownerSpec :=
  verified_of_meets ownerCode_read owner_meets

#assert_proved owner_verified

/-- `Owner.spec` without its `ensures`: the getter must still return an address. -/
def ownerSpecWithoutEnsures : String := "spec Owner {
  function setOwner(address newOwner) {
    reverts_if msg.value != 0 || msg.sender != owner;
  }

  function owner() returns (address) {
    reverts_if msg.value != 0;
  }
}
"

/-- A function that returns a value is proved with no `ensures`, too. -/
theorem owner_meets_without_ensures : Meets interface ownerCode ownerSpecWithoutEnsures := by
  vc_meets

#assert_proved owner_meets_without_ensures

-- the mutant: the report names the function, the half of its statement that fails and the path
/--
error: vc_meets: could not prove that ownerBuggyCode meets the specification of Owner.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the arguments), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

setOwner(address): when reverts_if holds, the call must revert; 1 goal left open:
σ : Storage
caller : AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
newOwner : ℕ
hnewOwner : newOwner < 2 ^ 160
hreverts_if : ¬↑value = 0 ∨ ¬↑↑caller = ↑(slotWord σ (UInt256.ofNat 0) % 2 ^ 160)
vc_0 : value = 0
⊢ False
-/
#guard_msgs in
example : Meets interface ownerBuggyCode ownerSpec := by
  vc_meets

-- the same results as JSON, one object per function, for `lean --json`
/--
info: {"error":null,"open":[],"ratsol":"function","signature":"setOwner(address)","status":"proved"}
---
info: {"error":null,"open":[],"ratsol":"function","signature":"owner()","status":"proved"}
-/
#guard_msgs in
set_option ratsol.vc.jsonReport true in
example : Meets interface ownerCode ownerSpec := by
  vc_meets

-- (the error is the report above; with each goal comes its SMT query)
/--
info: {"error":null,"open":[{"goals":["σ : Storage\ncaller : AccountAddress\nvalue : ℕ\nhvalue : value < 2 ^ 256\nnewOwner : ℕ\nhnewOwner : newOwner < 2 ^ 160\nhreverts_if : ¬↑value = 0 ∨ ¬↑↑caller = ↑(slotWord σ (UInt256.ofNat 0) % 2 ^ 160)\nvc_0 : value = 0\n⊢ False"],"queries":[{"args":["v2"],"caller":"v0","ghosts":[],"script":"(set-logic ALL)\n(set-option :produce-models true)\n(declare-fun sw (Int) Int)\n(declare-const v0 Int)\n(assert (>= v0 0))\n(assert (< v0 1461501637330902918203684832716283019655932542976))\n(declare-const v1 Int)\n(assert (>= v1 0))\n(declare-const v2 Int)\n(assert (>= v2 0))\n(declare-const v3 Int)\n(assert (>= v3 0))\n(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))\n(assert (< v1 115792089237316195423570985008687907853269984665640564039457584007913129639936))\n(assert (< v2 1461501637330902918203684832716283019655932542976))\n(assert (= v3 (sw 0)))\n(assert (or (not (= v1 0)) (not (= v0 (mod v3 1461501637330902918203684832716283019655932542976)))))\n(assert (= v1 0))\n(assert (not false))\n(check-sat)\n(get-value (v0 v1 v2 v3))\n","storage":[{"slot":0,"word":"v3"}],"sums":[],"value":"v1","witnesses":[]}],"requirement":"when reverts_if holds, the call must revert"}],"ratsol":"function","signature":"setOwner(address)","status":"open"}
---
info: {"error":null,"open":[],"ratsol":"function","signature":"owner()","status":"proved"}
-/
#guard_msgs (info, drop error) in
set_option ratsol.vc.jsonReport true in
example : Meets interface ownerBuggyCode ownerSpec := by
  vc_meets

end RatsolTest.Owner
