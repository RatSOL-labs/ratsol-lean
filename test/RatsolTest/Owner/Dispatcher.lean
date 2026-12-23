import RatsolTest.Owner.AccessCheckAny

/-!
# Owner example: the whole runtime dispatcher

The theorems run `callDispatcher` on Owner's complete runtime Yul (selector switch, callvalue check,
ABI decoding and its bounds and address-cleanliness checks, the access check, the storage update and
`return`), not a fragment.

Symbolic: the contract's storage `σ` (so the owner, and the upper 96 bits of slot 0, are arbitrary),
the caller, the `setOwner` argument `n` and, where stated, `msg.value` and the whole calldata. The
fuel is 100. Every theorem that runs the code is proved by symbolic execution alone (`vc_prove`);
`dispatcherNonOwnerReverts` combines three of them.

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
  stored owner, for any caller, and leaves the storage as it was (`dispatcherOwnerGetterKeeps`).
  `dispatcherGetterValueReverts`: with any other value it reverts.

Control: `mutantDispatcherAnyoneSets` proves that in `OwnerBuggy` (the check removed) any caller
sets the owner to any clean `n`, so `dispatcherNonOwnerReverts` depends on the check in the code.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul

/-! ## Outcomes -/

/-- The word written by `setOwner`: the old word's upper 96 bits, then `b`. -/
@[vc_unfold] abbrev newSlot0 (w : UInt256) (b : Nat) : UInt256 :=
  (w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor (UInt256.ofNat b)

/-- The owner stored in the contract's slot 0 after the call; `none` if the call failed. -/
@[vc_unfold]
def ownerAfter : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option AccountAddress
  | .error (.YulHalt s _) =>
      (s.toSharedState.accountMap.find? contractAddr).map (fun acc => storedOwner acc.storage)
  | .ok (s, _) => (s.toSharedState.accountMap.find? contractAddr).map (fun acc => storedOwner acc.storage)
  | _ => none

/-- The whole word in the contract's slot 0 after the call (0 if absent); `none` if the call failed. -/
@[vc_unfold]
def slot0After : Except EvmYul.Yul.Exception (EvmYul.Yul.State × List EvmYul.Literal) → Option UInt256
  | .error (.YulHalt s _) =>
      (s.toSharedState.accountMap.find? contractAddr).map
        (fun acc => (acc.storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0))
  | .ok (s, _) =>
      (s.toSharedState.accountMap.find? contractAddr).map
        (fun acc => (acc.storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0))
  | _ => none

/-! ## Theorems -/

/-- The stored owner's call with a clean address `n` (`0` included) succeeds and stores `n`. -/
theorem dispatcherOwnerSets (σ : Storage) (n : Nat) (hn : n < 2 ^ 160) :
    ownerAfter (callDispatcher 100 .none
      (txStateWith ownerCode σ (storedOwner σ) ⟨0⟩ (calldataOf selSetOwner [n])))
      = some (AccountAddress.ofUInt256 (.ofNat n)) := by
  vc_prove

#assert_proved dispatcherOwnerSets

/-- The whole of slot 0 after the owner's call: the old upper 96 bits are kept, and the low 160 bits
are `n`. -/
theorem dispatcherOwnerSetsSlot (σ : Storage) (n : Nat) (hn : n < 2 ^ 160) :
    slot0After (callDispatcher 100 .none
      (txStateWith ownerCode σ (storedOwner σ) ⟨0⟩ (calldataOf selSetOwner [n])))
      = some (newSlot0 ((σ.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0)) n) := by
  vc_prove

#assert_proved dispatcherOwnerSetsSlot

/-- `setOwner` is not payable: with any `msg.value ≠ 0` the call reverts, whoever calls and whatever
the argument. -/
theorem dispatcherValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (n : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller value (calldataOf selSetOwner [n]))) = true := by
  vc_prove

#assert_proved dispatcherValueReverts

/-- An argument word with a non-zero bit above bit 159 is not an address: the call reverts, whoever
calls (the owner included). -/
theorem dispatcherDirtyAddressReverts (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 256) (hd : 2 ^ 160 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selSetOwner [n]))) = true := by
  vc_prove

#assert_proved dispatcherDirtyAddressReverts

/-- With `msg.value = 0` and a clean address argument, a caller other than the stored owner reverts. -/
theorem dispatcherNonOwnerRevertsClean (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 160) (hne : caller ≠ storedOwner σ) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selSetOwner [n]))) = true := by
  vc_prove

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

/-- Calldata shorter than 4 bytes has no selector: the call reverts, for any caller, value and bytes. -/
theorem dispatcherShortCalldataReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h : cd.size < 4) :
    callReverted (callDispatcher 100 .none (txStateWith ownerCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherShortCalldataReverts

/-- A selector that is neither `setOwner` nor `owner` reverts (the contract has no fallback), for any
caller, value and calldata of at least 4 bytes. -/
theorem dispatcherUnknownSelectorReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (cd : ByteArray) (h4 : 4 ≤ cd.size)
    (h1 : selectorOf cd ≠ selSetOwner) (h2 : selectorOf cd ≠ selOwner) :
    callReverted (callDispatcher 100 .none (txStateWith ownerCode σ caller value cd)) = true := by
  vc_prove

#assert_proved dispatcherUnknownSelectorReverts

/-- The getter `owner()` with `msg.value = 0` returns exactly one 32-byte word, the stored owner
(ABI-encoded: zero-padded on the left), for any caller. `size_toByteArray` gives the 32 bytes and
`uInt256OfByteArray_toByteArray` reads them back as the owner. -/
theorem dispatcherOwnerGetter (σ : Storage) (caller : AccountAddress) :
    returnData (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selOwner [])))
      = some (UInt256.ofNat (storedOwner σ).val).toByteArray := by
  vc_prove

#assert_proved dispatcherOwnerGetter

/-- `owner()` is not payable either: any `msg.value ≠ 0` reverts. -/
theorem dispatcherGetterValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith ownerCode σ caller value (calldataOf selOwner []))) = true := by
  vc_prove

#assert_proved dispatcherGetterValueReverts

/-- `owner()` with `msg.value = 0` leaves the storage as it was. -/
theorem dispatcherOwnerGetterKeeps (σ : Storage) (caller : AccountAddress) :
    storageAfter (callDispatcher 100 .none
      (txStateWith ownerCode σ caller ⟨0⟩ (calldataOf selOwner []))) = some σ := by
  vc_prove

#assert_proved dispatcherOwnerGetterKeeps

/-! ## Control: the mutant -/

theorem mutantDispatcherAnyoneSets (σ : Storage) (caller : AccountAddress) (n : Nat)
    (hn : n < 2 ^ 160) :
    ownerAfter (callDispatcher 100 .none
      (txStateWith ownerBuggyCode σ caller ⟨0⟩ (calldataOf selSetOwner [n])))
      = some (AccountAddress.ofUInt256 (.ofNat n)) := by
  vc_prove

#assert_proved mutantDispatcherAnyoneSets

end RatsolTest.Owner
