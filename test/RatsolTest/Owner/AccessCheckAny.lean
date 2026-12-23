import RatsolTest.Owner.AccessCheck

/-!
# Owner example: the access check, with symbolic caller and symbolic storage

Generalises `accessCheckReverts`: the storage `σ` is arbitrary, so the owner is whatever address is
stored in the low 160 bits of slot 0 (any upper bits allowed), and the caller is any address.
In this fragment `sload(0)` simply becomes the term `(σ.find? 0).getD 0`, which stays symbolic.
Both theorems are proved by symbolic execution alone (`vc_prove`).

The concrete theorems `accessCheckReverts` (owner = alice, any caller number) and `ownerPasses` are
corollaries. The proofs for the whole dispatcher are in `RatsolTest.Owner.Dispatcher`.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- The 160-bit address mask. `solc` computes it as `sub(shl(160, 1), 1)`; `yul_exec` evaluates that
to this literal. -/
abbrev addrMask : UInt256 := UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffff

/-- The owner stored in slot 0 of `σ`: its low 160 bits. -/
@[vc_unfold] def storedOwner (σ : Storage) : AccountAddress :=
  AccountAddress.ofUInt256 (UInt256.land ((σ.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0)) addrMask)

theorem accessCheckRevertsAny (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (calldata : ByteArray) (hne : caller ≠ storedOwner σ) :
    reverted (exec 50 accessCheck .none (txStateWith ownerCode σ caller value calldata)) = true := by
  vc_prove

#assert_proved accessCheckRevertsAny

/-! ## Control: the owner passes, for any storage -/

theorem ownerPassesAny (σ : Storage) (value : UInt256) (calldata : ByteArray) :
    reverted (exec 50 accessCheck .none (txStateWith ownerCode σ (storedOwner σ) value calldata)) = false := by
  vc_prove

#assert_proved ownerPassesAny

/-! ## Concrete corollaries: owner = alice, caller = any number -/

theorem storedOwner_alice :
    storedOwner ((∅ : Storage).insert (UInt256.ofNat 0) (UInt256.ofNat alice))
      = AccountAddress.ofUInt256 (UInt256.ofNat alice) := by
  simp [storedOwner, find_slot0, alice]

theorem accessCheckReverts (c : Nat)
    (hne : AccountAddress.ofUInt256 (.ofNat c) ≠ AccountAddress.ofUInt256 (.ofNat alice)) :
    reverted (exec 50 accessCheck .none (txState ownerCode alice c 0 ByteArray.empty)) = true :=
  accessCheckRevertsAny _ _ _ _ (by rw [storedOwner_alice]; exact hne)

#assert_proved accessCheckReverts

theorem ownerPasses :
    reverted (exec 50 accessCheck .none (txState ownerCode alice alice 0 ByteArray.empty)) = false := by
  unfold txState
  rw [← storedOwner_alice]
  exact ownerPassesAny _ _ _

#assert_proved ownerPasses

end RatsolTest.Owner
