import RatsolTest.Owner.AccessCheckAny

/-!
# Owner example: the whole runtime dispatcher

The theorems run `callDispatcher` on Owner's complete runtime Yul (selector switch, callvalue check,
ABI decoding and its bounds and address-cleanliness checks, the access check, the storage update and
`return`), not a fragment.

Symbolic: the contract's storage `σ` (so the owner, and the upper 96 bits of slot 0, are arbitrary)
and the caller. Concrete: the call is `setOwner(bob)` with `msg.value = 0`, and the fuel is 100.

- `dispatcherNonOwnerReverts`: any caller other than the stored owner reverts.
- `dispatcherOwnerSets`: the stored owner's call succeeds, and afterwards the stored owner is `bob`;
  the upper 96 bits of slot 0 are preserved by the masking, whatever they were.

Control: `mutantDispatcherAnyoneSets` proves that in `OwnerBuggy` (the check removed) any caller
sets the owner, so `dispatcherNonOwnerReverts` depends on the check in the code.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi

/-! ## The calldata of `setOwner(bob)` (kernel-checked by `rfl`) -/

@[simp] theorem cd_size : (calldataOf selSetOwner [0xB0B]).size = 36 := by rfl

@[simp] theorem cd_word0 :
    uInt256OfByteArray ((calldataOf selSetOwner [0xB0B]).readBytes (UInt256.toNat (UInt256.ofNat 0)) 32)
      = UInt256.ofNat (0x13af4035 * 2 ^ 224) := by rfl

@[simp] theorem cd_word4 :
    uInt256OfByteArray ((calldataOf selSetOwner [0xB0B]).readBytes (UInt256.toNat (UInt256.ofNat 4)) 32)
      = UInt256.ofNat 0xB0B := by rfl

/-! ## Storage after `sstore(0, or(and(sload(0), shl(160, 0xff..ff)), b))` -/

/-- Setting the low 160 bits to `b` (`b < 2^160`) leaves exactly `b` under the address mask. -/
theorem setLow160 (w : UInt256) (b : Nat) (hb : b < 2 ^ 160) :
    ((w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor
      (UInt256.ofNat b)).land addrMask = UInt256.ofNat b := by
  apply ext'
  rw [land_val, lor_val, land_val]
  simp only [val_ofNat]
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt (by omega)
  rw [hb', Nat.and_comm, Nat.and_or_distrib_left, Nat.and_comm _ (_ &&& _), Nat.and_assoc]
  have h0 : 0xffffffffffffffffffffffff0000000000000000000000000000000000000000 % 2 ^ 256 &&&
      0xffffffffffffffffffffffffffffffffffffffff % 2 ^ 256 = 0 := by decide
  rw [h0, Nat.and_zero, Nat.zero_or]
  have h1 : 0xffffffffffffffffffffffffffffffffffffffff % 2 ^ 256 = 2 ^ 160 - 1 := by decide
  rw [h1, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]

/-- After that `sstore`, the stored owner is `b`. -/
theorem storedOwner_after_set {τ} (acc : Account τ) (w : UInt256) (b : Nat)
    (hb : b < 2 ^ 160) (hb0 : b ≠ 0) :
    AccountAddress.ofUInt256
      ((((acc.updateStorage (UInt256.ofNat 0)
          ((w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor
            (UInt256.ofNat b))).storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0)).land addrMask)
      = AccountAddress.ofUInt256 (UInt256.ofNat b) := by
  have hne : (w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor
      (UInt256.ofNat b) ≠ UInt256.ofNat 0 := by
    intro h0
    have := setLow160 w b hb
    rw [h0] at this
    simp at this
    omega
  rw [Ratsol.Yul.Account.updateStorage_of_ne _ _ _ hne]
  simp only [RBTree.RBMap.find?_insert, Std.ReflCmp.compare_self, ite_true, Option.getD_some]
  rw [setLow160 w b hb]

/-! ## Outcomes -/

/-- `true` iff the call ended in `Revert`. -/
def callReverted : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Bool
  | .error .Revert => true
  | _ => false

/-- The owner stored in the contract's slot 0 after the call; `none` if the call failed. -/
def ownerAfter : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option AccountAddress
  | .error (.YulHalt s _) =>
      (s.toSharedState.accountMap.find? contractAddr).map (fun acc => storedOwner acc.storage)
  | .ok (s, _) => (s.toSharedState.accountMap.find? contractAddr).map (fun acc => storedOwner acc.storage)
  | _ => none

/-! ## Theorems -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem dispatcherNonOwnerReverts (σ : Storage) (caller : AccountAddress)
    (hne : caller ≠ storedOwner σ) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selSetOwner [bob]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, ownerCode, bob]
  yul_exec [checkFiresAny _ _ hne]

#assert_proved dispatcherNonOwnerReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem dispatcherOwnerSets (σ : Storage) :
    ownerAfter (callDispatcher 100 .none
      (txStateWith ownerCode σ (storedOwner σ) ⟨0⟩ (calldataOf selSetOwner [bob])))
      = some (AccountAddress.ofUInt256 (.ofNat bob)) := by
  simp only [ownerAfter, callDispatcher, txStateWith, ownerCode, bob]
  yul_exec [storedOwner, checkPassesAny]
  exact storedOwner_after_set _ _ 0xB0B (by decide) (by decide)

#assert_proved dispatcherOwnerSets

/-! ## Control: the mutant -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem mutantDispatcherAnyoneSets (σ : Storage) (caller : AccountAddress) :
    ownerAfter (callDispatcher 100 .none
      (txStateWith ownerBuggyCode σ caller ⟨0⟩ (calldataOf selSetOwner [bob])))
      = some (AccountAddress.ofUInt256 (.ofNat bob)) := by
  simp only [ownerAfter, callDispatcher, txStateWith, ownerBuggyCode, bob]
  yul_exec [storedOwner]
  exact storedOwner_after_set _ _ 0xB0B (by decide) (by decide)

#assert_proved mutantDispatcherAnyoneSets

end RatsolTest.Owner
