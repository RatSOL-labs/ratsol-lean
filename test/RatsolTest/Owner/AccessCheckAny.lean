import RatsolTest.Owner.AccessCheck

/-!
# Owner example: the access check, with symbolic caller and symbolic storage

Generalises `accessCheckReverts`: the storage `σ` is arbitrary, so the owner is whatever address is
stored in the low 160 bits of slot 0 (any upper bits allowed), and the caller is any address.
No `RBMap` reasoning is needed: `sload(0)` becomes the term `(σ.find? 0).getD 0`, which stays symbolic.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast

/-- The 160-bit address mask. `solc` computes it as `sub(shl(160, 1), 1)`; `yul_exec` evaluates that
to this literal. -/
abbrev addrMask : UInt256 := UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffff

/-- The owner stored in slot 0 of `σ`: its low 160 bits. -/
def storedOwner (σ : Storage) : AccountAddress :=
  AccountAddress.ofUInt256 (UInt256.land ((σ.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0)) addrMask)

/-- `iszero(eq(caller, owner))` is non-zero when the caller is not the owner, for any owner word `w`. -/
theorem checkFiresAny (a : AccountAddress) (w : UInt256)
    (h : a ≠ AccountAddress.ofUInt256 w) :
    ¬ (((UInt256.ofNat a.val).eq w).isZero = UInt256.ofNat 0) := by
  have hne : UInt256.ofNat a.val ≠ w := by
    intro e; apply h; rw [← ofUInt256_val a, e]
  simp [UInt256.eq, UInt256.isZero, hne]
  decide

set_option maxRecDepth 100000 in
theorem accessCheckRevertsAny (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (calldata : ByteArray) (hne : caller ≠ storedOwner σ) :
    reverted (exec 50 accessCheck .none (txStateWith ownerCode σ caller value calldata)) = true := by
  simp only [reverted, accessCheck, txStateWith]
  yul_exec
  simp [find_account, checkFiresAny _ _ hne]

#assert_proved accessCheckRevertsAny

/-! ## Control: the owner passes, for any storage -/

theorem addrMask_val : addrMask.val.val = 2 ^ 160 - 1 := rfl

theorem land_val (w m : UInt256) : (UInt256.land w m).val.val = w.val.val &&& m.val.val := by
  simp only [UInt256.land, Fin.land, Fin.val_mk]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left w.val.isLt)

/-- A masked word fits in 160 bits. -/
theorem masked_lt (w : UInt256) : (UInt256.land w addrMask).val.val < 2 ^ 160 := by
  rw [land_val, addrMask_val]
  exact Nat.and_lt_two_pow _ (by omega)

/-- A word below `2^160` survives the round trip through `AccountAddress`. -/
theorem roundtrip (x : UInt256) (hx : x.val.val < 2 ^ 160) :
    UInt256.ofNat (AccountAddress.ofUInt256 x).val = x := by
  have hA : AccountAddress.size = 2 ^ 160 := by decide
  cases x with
  | mk v =>
    simp only [AccountAddress.ofUInt256, UInt256.ofNat, Id.run, Fin.ofNat, UInt256.mk.injEq]
    apply Fin.ext
    simp only at hx ⊢
    rw [hA, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx]
    exact Nat.mod_eq_of_lt v.isLt

theorem masked_roundtrip (w : UInt256) :
    UInt256.ofNat (AccountAddress.ofUInt256 (UInt256.land w addrMask)).val = UInt256.land w addrMask :=
  roundtrip _ (masked_lt w)

theorem checkPassesAny (w : UInt256) :
    ((UInt256.ofNat (AccountAddress.ofUInt256 (UInt256.land w addrMask)).val).eq
      (UInt256.land w addrMask)).isZero = UInt256.ofNat 0 := by
  rw [masked_roundtrip]
  simp [UInt256.eq, UInt256.isZero]
  decide

set_option maxRecDepth 100000 in
theorem ownerPassesAny (σ : Storage) (value : UInt256) (calldata : ByteArray) :
    reverted (exec 50 accessCheck .none (txStateWith ownerCode σ (storedOwner σ) value calldata)) = false := by
  simp only [reverted, accessCheck, txStateWith, storedOwner]
  yul_exec
  simp [find_account, checkPassesAny]

#assert_proved ownerPassesAny

/-! ## Concrete corollaries: owner = alice, caller = any number -/

theorem storedOwner_alice :
    storedOwner ((∅ : Storage).insert (UInt256.ofNat 0) (UInt256.ofNat alice))
      = AccountAddress.ofUInt256 (UInt256.ofNat alice) := by
  simp [storedOwner, find_slot0, flip, alice]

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
