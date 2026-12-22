import RatsolTest.Owner.Spec
import RatsolTest.VC.Loop
import Ratsol.Axioms

/-!
# Owner example: the revert directions by symbolic execution

The first half of each statement in `Spec.lean` (when the call reverts), proved by `vc_loop` with no
reasoning specific to Owner: the proof brings the value into `ofNat` form, unfolds the statement's
definitions, adds the code equations and runs the loop. `Spec.lean` proves the same from the
hand-written theorems of `Dispatcher.lean`.

Control: on `OwnerBuggy`, which has no access check, the same proof of `setOwner`'s revert direction
does not close (a caller other than the owner is not reverted).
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

/-- `owner()` reverts when `msg.value ≠ 0`: the first half of `ownerGetterStatement ownerCode`. -/
theorem ownerGetterRevertsAuto (σ : Storage) (caller : AccountAddress) (value : UInt256) :
    (value.toNat : Int) ≠ 0 → callReverted (call ownerCode σ caller value selOwner []) = true := by
  intro h
  obtain ⟨v, hv, rfl⟩ := exists_ofNat value
  simp only [Ratsol.Spec.call, selOwner, callReverted, callDispatcher, txStateWith] at h ⊢
  add_code_eqns
  vc_loop

#assert_proved ownerGetterRevertsAuto

-- the two theorems are the first halves of the statements: with the second halves they give them
example (hs : ∀ σ caller value newOwner, newOwner < 2 ^ 160 →
      ¬((value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ) →
        ∃ σ', storageAfter (call ownerCode σ caller value selSetOwner [newOwner]) = some σ' ∧
          (ownerIn σ' : Int) = newOwner) :
    setOwnerStatement ownerCode :=
  fun σ caller value newOwner hn =>
    ⟨setOwnerRevertsAuto σ caller value newOwner hn, hs σ caller value newOwner hn⟩

example (hs : ∀ σ caller value, ¬(value.toNat : Int) ≠ 0 →
      let r := call ownerCode σ caller value selOwner []
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 160 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = ownerIn σ' ∧ (ownerIn σ' : Int) = ownerIn σ) :
    ownerGetterStatement ownerCode :=
  fun σ caller value => ⟨ownerGetterRevertsAuto σ caller value, hs σ caller value⟩

-- the mutant: the same proof runs without error and leaves a goal open
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (newOwner : Nat),
      newOwner < 2 ^ 160 → (value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ →
        callReverted (call ownerBuggyCode σ caller value selSetOwner [newOwner]) = true) by
    intro σ caller value newOwner hn h
    obtain ⟨v, hv, rfl⟩ := exists_ofNat value
    simp only [Ratsol.Spec.call, selSetOwner, ownerIn, ownerField, Field.get, bits, callReverted,
      callDispatcher, txStateWith] at h ⊢
    add_code_eqns
    vc_loop
  trivial

-- the same check on Owner itself fails: the proof closes the goal there
example : True := by
  fail_if_success leaves_goal (∀ (σ : Storage) (caller : AccountAddress) (value : UInt256)
      (newOwner : Nat), newOwner < 2 ^ 160 → (value.toNat : Int) ≠ 0 ∨ (caller.val : Int) ≠ ownerIn σ →
        callReverted (call ownerCode σ caller value selSetOwner [newOwner]) = true) by
    intro σ caller value newOwner hn h
    obtain ⟨v, hv, rfl⟩ := exists_ofNat value
    simp only [Ratsol.Spec.call, selSetOwner, ownerIn, ownerField, Field.get, bits, callReverted,
      callDispatcher, txStateWith] at h ⊢
    add_code_eqns
    vc_loop
  trivial

end RatsolTest.Owner
