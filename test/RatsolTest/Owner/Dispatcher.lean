import RatsolTest.Owner.AccessCheckAny

/-!
# Owner example: the whole runtime dispatcher

The theorems run `callDispatcher` on Owner's complete runtime Yul (selector switch, callvalue check,
ABI decoding and its bounds and address-cleanliness checks, the access check, the storage update and
`return`), not a fragment.

Symbolic: the contract's storage `σ` (so the owner, and the upper 96 bits of slot 0, are arbitrary),
the caller, the `setOwner` argument `n` and, where stated, `msg.value` and the whole calldata. The
calldata is read through the general lemmas of `Ratsol.Abi.Calldata`. The fuel is 100.

- `dispatcherValueReverts`: a `setOwner` call with any `msg.value ≠ 0` reverts (it is not payable).
- `dispatcherDirtyAddressReverts`: an argument word with a bit set above bit 159 reverts, even for the
  owner.
- `dispatcherNonOwnerReverts`: any caller other than the stored owner reverts, for any argument word
  and any `msg.value`. It combines the two theorems above with `dispatcherNonOwnerRevertsClean`.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts`: calldata shorter than 4 bytes,
  or with a selector other than `setOwner` and `owner`, reverts (any caller, value and bytes).
- `dispatcherOwnerSets`: the stored owner's call with `msg.value = 0` and any clean address `n`
  succeeds, and afterwards the stored owner is `n`. This includes `n = 0`, where the new word can be
  0 and `sstore` erases the slot.
- `dispatcherOwnerSetsSlot`: the same call leaves the whole of slot 0 as the old upper 96 bits followed
  by `n`, so the upper bits are kept.
- `dispatcherOwnerGetter`: `owner()` with `msg.value = 0` returns exactly the 32-byte encoding of the
  stored owner, for any caller. `dispatcherGetterValueReverts`: with any other value it reverts.

Control: `mutantDispatcherAnyoneSets` proves that in `OwnerBuggy` (the check removed) any caller
sets the owner to any clean `n`, so `dispatcherNonOwnerReverts` depends on the check in the code.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul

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

/-- The word written by `setOwner`: the old word's upper 96 bits, then `b`. -/
abbrev newSlot0 (w : UInt256) (b : Nat) : UInt256 :=
  (w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor (UInt256.ofNat b)

/-- After that `sstore`, the stored owner is `b`. If the new word is 0 (`b = 0` and the upper 96 bits
were 0), `sstore` erases the slot, and an absent slot also reads as owner 0. -/
theorem storedOwner_after_set {τ} (acc : Account τ) (w : UInt256) (b : Nat) (hb : b < 2 ^ 160) :
    AccountAddress.ofUInt256
      ((((acc.updateStorage (UInt256.ofNat 0) (newSlot0 w b)).storage.find? (UInt256.ofNat 0)).getD
        (UInt256.ofNat 0)).land addrMask)
      = AccountAddress.ofUInt256 (UInt256.ofNat b) := by
  rw [Ratsol.Yul.Account.getD_find?_updateStorage, setLow160 w b hb]

/-! ## The address argument

`solc` checks that the argument is a clean address: `_2 := and(value, sub(shl(160, 1), 1))`, then
`if iszero(eq(value, _2)) { revert(0, 0) }`. `yul_exec` evaluates powers of two to numerals before these
facts can be used, so proofs restate them with `simp only [Nat.reducePow] at ...`. -/

/-- Masking an argument word to 160 bits. -/
theorem and_addr_mod (n : Nat) :
    (n &&& 0xffffffffffffffffffffffffffffffffffffffff) % 2 ^ 256 = n % 2 ^ 160 := by
  rw [show (0xffffffffffffffffffffffffffffffffffffffff : Nat) = 2 ^ 160 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

/-- A clean address is unchanged by the mask. -/
theorem and_addr_of_lt (n : Nat) (hn : n < 2 ^ 160) :
    n &&& 0xffffffffffffffffffffffffffffffffffffffff = n := by
  rw [show (0xffffffffffffffffffffffffffffffffffffffff : Nat) = 2 ^ 160 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hn]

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

/-- The whole word in the contract's slot 0 after the call (0 if absent); `none` if the call failed. -/
def slot0After : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option UInt256
  | .error (.YulHalt s _) =>
      (s.toSharedState.accountMap.find? contractAddr).map
        (fun acc => (acc.storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0))
  | .ok (s, _) =>
      (s.toSharedState.accountMap.find? contractAddr).map
        (fun acc => (acc.storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0))
  | _ => none

/-- The return data, if the call returned (`return` halts with `YulHalt`). -/
def returnData : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option ByteArray
  | .error (.YulHalt s _) => some s.toSharedState.H_return
  | _ => none

/-- `mstore(64, 0x80)`, `mstore(0x80, v)`, `return(0x80, 32)` from empty memory returns exactly the
32 bytes of `v`. -/
theorem return_after_mstores (ms : MachineState) (hm : ms.memory.size = 0) (v : UInt256) :
    (((ms.mstore (UInt256.ofNat 64) (UInt256.ofNat 128)).mstore (UInt256.ofNat 128) v).evmReturn
        (UInt256.ofNat 128) (UInt256.ofNat 32)).H_return = v.toByteArray := by
  have h1 : (ms.mstore (UInt256.ofNat 64) (UInt256.ofNat 128)).memory.size = 96 := by
    rw [mstore_memory _ _ _ (by simp [hm])]
    simp [hm, ByteArray.size_append, size_zeroesNat, size_toByteArray]
  rw [evmReturn_H_return, mstore_memory _ _ _ (by rw [h1]; simp)]
  simp only [toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  exact readWithPadding_append _ _ 128 (by simp [h1, ByteArray.size_append, size_zeroesNat])
    (size_toByteArray _)

/-! ## Theorems -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The stored owner's call with a clean address `n` (`0` included) succeeds and stores `n`. -/
theorem dispatcherOwnerSets (σ : Storage) (n : Nat) (hn : n < 2 ^ 160) :
    ownerAfter (callDispatcher 100 .none
      (txStateWith ownerCode σ (storedOwner σ) ⟨0⟩ (calldataOf selSetOwner [n])))
      = some (AccountAddress.ofUInt256 (.ofNat n)) := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [ownerAfter, callDispatcher, txStateWith, ownerCode, selSetOwner]
  yul_exec [storedOwner, checkPassesAny, h256, h160, hm, and_addr_of_lt n hn]
  exact storedOwner_after_set _ _ n hn

#assert_proved dispatcherOwnerSets

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The whole of slot 0 after the owner's call: the old upper 96 bits are kept, and the low 160 bits
are `n`. -/
theorem dispatcherOwnerSetsSlot (σ : Storage) (n : Nat) (hn : n < 2 ^ 160) :
    slot0After (callDispatcher 100 .none
      (txStateWith ownerCode σ (storedOwner σ) ⟨0⟩ (calldataOf selSetOwner [n])))
      = some (newSlot0 ((σ.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0)) n) := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [slot0After, callDispatcher, txStateWith, ownerCode, selSetOwner]
  yul_exec [storedOwner, checkPassesAny, h256, h160, hm, and_addr_of_lt n hn]
  exact Ratsol.Yul.Account.getD_find?_updateStorage _ _ _

#assert_proved dispatcherOwnerSetsSlot

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `setOwner` is not payable: with any `msg.value ≠ 0` the call reverts, whoever calls and whatever
the argument. -/
theorem dispatcherValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller value (calldataOf selSetOwner [n]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, ownerCode, selSetOwner]
  yul_exec [hv]

#assert_proved dispatcherValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- An argument word with a non-zero bit above bit 159 is not an address: the call reverts, whoever
calls (the owner included). -/
theorem dispatcherDirtyAddressReverts (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 256) (hd : 2 ^ 160 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selSetOwner [n]))) = true := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  have hdirty : (n = n % 2 ^ 160) = False :=
    eq_false fun h => absurd (h ▸ Nat.mod_lt n (by decide) : n < 2 ^ 160) (by omega)
  simp only [Nat.reducePow] at h256 hm hdirty
  simp only [callReverted, callDispatcher, txStateWith, ownerCode, selSetOwner]
  yul_exec [h256, hm, hdirty]

#assert_proved dispatcherDirtyAddressReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- With `msg.value = 0` and a clean address argument, a caller other than the stored owner reverts. -/
theorem dispatcherNonOwnerRevertsClean (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 160) (hne : caller ≠ storedOwner σ) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selSetOwner [n]))) = true := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [callReverted, callDispatcher, txStateWith, ownerCode, selSetOwner]
  yul_exec [checkFiresAny _ _ hne, h256, h160, hm]

#assert_proved dispatcherNonOwnerRevertsClean

/-- Any caller other than the stored owner reverts, for any argument word and any `msg.value`. -/
theorem dispatcherNonOwnerReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hn : n < 2 ^ 256) (hne : caller ≠ storedOwner σ) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller value (calldataOf selSetOwner [n]))) = true := by
  by_cases hv : value = UInt256.ofNat 0
  · subst hv
    by_cases hc : n < 2 ^ 160
    · exact dispatcherNonOwnerRevertsClean σ caller n hc hne
    · exact dispatcherDirtyAddressReverts σ caller n hn (by omega)
  · exact dispatcherValueReverts σ caller value n hv

#assert_proved dispatcherNonOwnerReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- Calldata shorter than 4 bytes has no selector: the call reverts, for any caller, value and bytes. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith ownerCode σ caller value cd)) = true := by
  have hmod : cd.size % 2 ^ 256 = cd.size := Nat.mod_eq_of_lt (by omega)
  have hgt : (3 < cd.size) = False := eq_false (by omega)
  simp only [Nat.reducePow] at hmod
  simp only [callReverted, callDispatcher, txStateWith, ownerCode]
  yul_exec [hmod, hgt]

#assert_proved dispatcherShortCalldataReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- A selector that is neither `setOwner` nor `owner` reverts (the contract has no fallback), for any
caller, value and calldata of at least 4 bytes. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size) (hs : cd.size < 2 ^ 256)
    (h1 : selectorOf cd ≠ selSetOwner) (h2 : selectorOf cd ≠ selOwner) :
    callReverted (callDispatcher 100 .none (txStateWith ownerCode σ caller value cd)) = true := by
  have hmod : cd.size % 2 ^ 256 = cd.size := Nat.mod_eq_of_lt hs
  have hgt : (3 < cd.size) = True := eq_true (by omega)
  have hsm : selectorOf cd % 2 ^ 256 = selectorOf cd :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (selectorOf_lt cd) (by decide))
  have h1' : (selSetOwner = selectorOf cd) = False := eq_false (Ne.symm h1)
  have h2' : (selOwner = selectorOf cd) = False := eq_false (Ne.symm h2)
  simp only [selSetOwner, selOwner] at h1' h2'
  simp only [Nat.reducePow] at hmod hsm
  simp only [callReverted, callDispatcher, txStateWith, ownerCode]
  yul_exec [hmod, hgt, selector_eq cd h4, hsm, h1', h2', List.find?_cons, List.find?_nil]

#assert_proved dispatcherUnknownSelectorReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The getter `owner()` with `msg.value = 0` returns exactly one 32-byte word, the stored owner
(ABI-encoded: zero-padded on the left), for any caller. `size_toByteArray` gives the 32 bytes and
`uInt256OfByteArray_toByteArray` reads them back as the owner. -/
theorem dispatcherOwnerGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selOwner [])))
      = some (UInt256.ofNat (storedOwner σ).val).toByteArray := by
  have hsel : selectorOf (calldataOf selOwner []) = selOwner % 2 ^ 32 := selectorOf_calldataOf _ _
  simp only [selOwner, Nat.reducePow, Nat.reduceMod] at hsel
  simp only [returnData, callDispatcher, txStateWith, ownerCode, storedOwner]
  yul_exec [selector_eq (calldataOf selOwner []) (by rw [size_calldataOf_nil]), hsel]
  rw [masked_roundtrip]
  exact return_after_mstores _ rfl _

#assert_proved dispatcherOwnerGetter

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `owner()` is not payable either: any `msg.value ≠ 0` reverts. -/
theorem dispatcherGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller value (calldataOf selOwner []))) = true := by
  have hsel : selectorOf (calldataOf selOwner []) = selOwner % 2 ^ 32 := selectorOf_calldataOf _ _
  simp only [selOwner, Nat.reducePow, Nat.reduceMod] at hsel
  simp only [callReverted, callDispatcher, txStateWith, ownerCode]
  yul_exec [hv, selector_eq (calldataOf selOwner []) (by rw [size_calldataOf_nil]), hsel]

#assert_proved dispatcherGetterValueReverts

/-! ## Control: the mutant -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem mutantDispatcherAnyoneSets (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 160) :
    ownerAfter (callDispatcher 100 .none
      (txStateWith ownerBuggyCode σ caller ⟨0⟩ (calldataOf selSetOwner [n])))
      = some (AccountAddress.ofUInt256 (.ofNat n)) := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt (by omega)
  have h160 : n % 2 ^ 160 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h256 h160 hm
  simp only [ownerAfter, callDispatcher, txStateWith, ownerBuggyCode, selSetOwner]
  yul_exec [storedOwner, h256, h160, hm, and_addr_of_lt n hn]
  exact storedOwner_after_set _ _ n hn

#assert_proved mutantDispatcherAnyoneSets

end RatsolTest.Owner
