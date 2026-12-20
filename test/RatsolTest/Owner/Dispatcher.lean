import RatsolTest.Owner.AccessCheckAny

/-!
# Owner example: the whole runtime dispatcher

The theorems run `callDispatcher` on Owner's complete runtime Yul (selector switch, callvalue check,
ABI decoding and its bounds and address-cleanliness checks, the access check, the storage update and
`return`), not a fragment.

Symbolic: the contract's storage `σ` (so the owner, and the upper 96 bits of slot 0, are arbitrary),
the caller, the `setOwner` argument `n` and, where stated, `msg.value`. The calldata is
`calldataOf selSetOwner [n]`, read through the general lemmas of `Ratsol.Abi.Calldata`. The fuel is 100.

- `dispatcherValueReverts`: any `msg.value ≠ 0` reverts (`setOwner` is not payable).
- `dispatcherDirtyAddressReverts`: an argument word with a bit set above bit 159 reverts.
- `dispatcherNonOwnerReverts`: any caller other than the stored owner reverts, for any argument word
  and any `msg.value`.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts`: calldata shorter than 4 bytes,
  or with a selector other than `setOwner` and `owner`, reverts (any caller, value and bytes).
- `dispatcherOwnerSets`: the stored owner's call with `msg.value = 0` and any clean address `n`
  succeeds, and afterwards the stored owner is `n`; the upper 96 bits of slot 0 are preserved by the
  masking, whatever they were. This includes `n = 0`, where the new word can be 0 and `sstore`
  erases the slot.

Control: `mutantDispatcherAnyoneSets` proves that in `OwnerBuggy` (the check removed) any caller
sets the owner to any clean `n`, so `dispatcherNonOwnerReverts` depends on the check in the code.
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi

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

/-- After that `sstore`, the stored owner is `b`. If the new word is 0 (`b = 0` and the upper 96 bits
were 0), `sstore` erases the slot, and an absent slot also reads as owner 0. -/
theorem storedOwner_after_set {τ} (acc : Account τ) (w : UInt256) (b : Nat) (hb : b < 2 ^ 160) :
    AccountAddress.ofUInt256
      ((((acc.updateStorage (UInt256.ofNat 0)
          ((w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor
            (UInt256.ofNat b))).storage.find? (UInt256.ofNat 0)).getD (UInt256.ofNat 0)).land addrMask)
      = AccountAddress.ofUInt256 (UInt256.ofNat b) := by
  by_cases hz : (w.land (UInt256.ofNat 0xffffffffffffffffffffffff0000000000000000000000000000000000000000)).lor
      (UInt256.ofNat b) = UInt256.ofNat 0
  · have h := setLow160 w b hb
    rw [hz] at h ⊢
    rw [Ratsol.Yul.Account.updateStorage_zero, Ratsol.Yul.RBMap.find?_erase_self, Option.getD_none, h]
  · rw [Ratsol.Yul.Account.updateStorage_of_ne _ _ _ hz]
    simp only [RBTree.RBMap.find?_insert, Std.ReflCmp.compare_self, ite_true, Option.getD_some]
    rw [setLow160 w b hb]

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
  have hlt : (cd.size < 4) = True := eq_true h
  simp only [Nat.reducePow] at hmod
  simp only [callReverted, callDispatcher, txStateWith, ownerCode]
  yul_exec [hmod, hlt]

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
  have hlt : (cd.size < 4) = False := eq_false (by omega)
  have hsm : selectorOf cd % 2 ^ 256 = selectorOf cd :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (selectorOf_lt cd) (by decide))
  have h1' : (selSetOwner = selectorOf cd) = False := eq_false (Ne.symm h1)
  have h2' : (selOwner = selectorOf cd) = False := eq_false (Ne.symm h2)
  simp only [selSetOwner, selOwner] at h1' h2'
  simp only [Nat.reducePow] at hmod hsm
  simp only [callReverted, callDispatcher, txStateWith, ownerCode]
  yul_exec [hmod, hlt, selector_eq cd h4, hsm, h1', h2', List.find?_cons, List.find?_nil]

#assert_proved dispatcherUnknownSelectorReverts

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
