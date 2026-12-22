import RatsolTest.Owner.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# Owner example: the specification by symbolic execution

`ownerCode` meets `Owner.spec` by `vc_meets` alone (`owner_meets`): the tactic states the theorem of
each function from the specification and proves it by symbolic execution, with nothing written for
Owner.

The statements written out in `Spec.lean` are proved by `vc_loop` the same way, in each direction of
each statement (`setOwnerAuto`, `ownerGetterAuto`): the proof brings the value into `ofNat` form,
unfolds the statement's definitions, adds the code equations and runs the loop.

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
  intro h
  obtain ⟨v, hv, rfl⟩ := exists_ofNat value
  simp only [Ratsol.Spec.call, selSetOwner, ownerIn, ownerField, Field.get, bits, callReverted,
    callDispatcher, txStateWith] at h ⊢
  add_code_eqns
  vc_loop

#assert_proved setOwnerRevertsAuto

/-- `setOwner` sets the owner when `msg.value = 0` and the caller is the owner: the second half of
    `setOwnerStatement ownerCode`. -/
theorem setOwnerSucceedsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (newOwner : Nat) (hn : newOwner < 2 ^ 160) :
    ¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ) →
      ∃ σ', storageAfter (call ownerCode σ caller value selSetOwner [newOwner]) = some σ' ∧
        (ownerIn σ' : Int) = newOwner := by
  intro h
  obtain ⟨v, hv, rfl⟩ := exists_ofNat value
  simp only [Ratsol.Spec.call, selSetOwner, ownerIn, ownerField, Field.get, bits, storageAfter,
    callDispatcher, txStateWith] at h ⊢
  add_code_eqns
  vc_loop

#assert_proved setOwnerSucceedsAuto

/-- `setOwnerStatement ownerCode`, both halves by `vc_loop`. -/
theorem setOwnerAuto : setOwnerStatement ownerCode := fun σ caller value newOwner hn =>
  ⟨setOwnerRevertsAuto σ caller value newOwner hn, setOwnerSucceedsAuto σ caller value newOwner hn⟩

#assert_proved setOwnerAuto

/-- `owner()` reverts when `msg.value ≠ 0`: the first half of `ownerGetterStatement ownerCode`. -/
theorem ownerGetterRevertsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256) :
    (value.toNat : Int) ≠ 0 → callReverted (call ownerCode σ caller value selOwner []) = true := by
  intro h
  obtain ⟨v, hv, rfl⟩ := exists_ofNat value
  simp only [Ratsol.Spec.call, selOwner, callReverted, callDispatcher, txStateWith] at h ⊢
  add_code_eqns
  vc_loop

#assert_proved ownerGetterRevertsAuto

/-- `owner()` returns the stored owner and keeps storage when `msg.value = 0`: the second half of
    `ownerGetterStatement ownerCode`. -/
theorem ownerGetterSucceedsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256) :
    ¬(value.toNat : Int) ≠ 0 →
      let r := call ownerCode σ caller value selOwner []
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 160 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = ownerIn σ' ∧ (ownerIn σ' : Int) = ownerIn σ := by
  intro h
  obtain ⟨v, hv, rfl⟩ := exists_ofNat value
  simp only [Ratsol.Spec.call, selOwner, ownerIn, ownerField, Field.get, bits, storageAfter,
    returnData, callDispatcher, txStateWith] at h ⊢
  add_code_eqns
  vc_loop

#assert_proved ownerGetterSucceedsAuto

/-- `ownerGetterStatement ownerCode`, both halves by `vc_loop`. -/
theorem ownerGetterAuto : ownerGetterStatement ownerCode := fun σ caller value =>
  ⟨ownerGetterRevertsAuto σ caller value, ownerGetterSucceedsAuto σ caller value⟩

#assert_proved ownerGetterAuto

/-- `ownerCode` meets `Owner.spec`. -/
theorem owner_meets : Meets interface ownerCode ownerSpec := by
  vc_meets

#assert_proved owner_meets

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

end RatsolTest.Owner
