import RatsolTest.Token.Code
import Ratsol

/-!
# Token example: `transfer`

`transfer(to, amount)` moves `amount` from the caller's balance to `to`'s and returns `true`. Its Yul
checks the caller's balance with `require` and a message, subtracts with `solc`'s checked
subtraction, writes the caller's balance, then reads, adds to and writes the receiver's balance with
the checked addition. The theorems run `callDispatcher` on Token's complete runtime Yul, with
symbolic storage `σ`, caller, receiver and amount, and fuel 100.

Storage: `balanceOf[a]` at `balSlot a` (`mappingSlot 0 a`), `totalSupply` at slot 1.

- `transferMoves`: when the caller has at least `amount` and the receiver's new balance fits, the
  call returns `true` (ABI-encoded), the caller's balance drops by `amount` and the receiver's grows
  by it. The receiver's balance is read after the caller's is written, so the theorem needs the two
  slots to differ (`hne`); `transferMovesBetween` gets that from `MappingSlotsInjective 2` for two
  different addresses.
- `transferToSelfKeeps`: a transfer to oneself, with enough balance, returns `true` and leaves the
  balance as it was; `transferToSelfKeepsOtherSlots`: and every other slot.
- `transferKeepsOtherSlots`: a transfer that moves the amount leaves every other slot as it was (no
  assumption about keccak256); `transferKeepsOtherBalances` and `transferKeepsTotalSupply`: in
  particular every other balance and `totalSupply`, assuming `MappingSlotsInjective 2`.
- `transferInsufficientReverts`: with less than `amount`, the call reverts with
  `Error("insufficient balance")` as revert data.
- `transferReceiverOverflowPanics`: when the receiver's balance would overflow, the call reverts with
  `Panic(0x11)`, from the checked addition.
- `transferValueReverts`: `transfer` is not payable. `transferDirtyAddressReverts`: an argument word
  with a bit set above bit 159 is not an address, and the call reverts.

Every theorem that runs the code is proved by symbolic execution alone (`vc_prove`);
`transferMovesBetween`, `transferKeepsOtherBalances` and `transferKeepsTotalSupply` follow from them
under `MappingSlotsInjective 2`.

Control: `mutantSelfTransferMints` proves that in `TokenBuggy`, which reads both balances before
writing either, a transfer to oneself adds `amount` to the balance. So `transferToSelfKeeps` depends
on the receiver's balance being read after the caller's is written.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- The slot of `balanceOf[a]`. -/
@[vc_unfold] def balSlot (a : AccountAddress) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a.val)

/-- `balanceOf[a]` in storage `σ` (0 if absent). -/
@[vc_unfold] def balanceOf (σ : Storage) (a : AccountAddress) : UInt256 := (σ.find? (balSlot a)).getD (.ofNat 0)

/-- Under collision freedom for Token's two static slots, a balance is never in slot 1,
`totalSupply`. -/
theorem balSlot_ne_totalSupply (hinj : MappingSlotsInjective 2) (a : AccountAddress) :
    balSlot a ≠ .ofNat 1 :=
  hinj.ne_static (by decide) (by decide) a

/-- The hypothesis of the theorems below has a model, for Token's two static slots. -/
example : ∃ f, SlotsInjective f 2 := slotsInjective_satisfiable 2 (by decide)

/-! ## A transfer that moves the amount -/

set_option maxHeartbeats 4000000 in
/-- With enough balance, a transfer between two slots returns `true` and moves `amount`. -/
theorem transferMoves (σ : Storage) (caller dest : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256)
    (hne : balSlot dest ≠ balSlot caller) (hle : amt ≤ (balanceOf σ caller).toNat)
    (hfit : (balanceOf σ dest).toNat + amt < 2 ^ 256) :
    let r := callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt]))
    slotAfter (balSlot caller) r = some (.ofNat ((balanceOf σ caller).toNat - amt))
      ∧ slotAfter (balSlot dest) r = some (.ofNat ((balanceOf σ dest).toNat + amt))
      ∧ returnData r = some (UInt256.ofNat 1).toByteArray := by
  vc_prove

#assert_proved transferMoves

/-- Between two different addresses, assuming keccak256 gives them different slots. -/
theorem transferMovesBetween (hinj : MappingSlotsInjective 2) (σ : Storage) (caller dest : AccountAddress)
    (amt : Nat) (ha : amt < 2 ^ 256) (hd : dest ≠ caller) (hle : amt ≤ (balanceOf σ caller).toNat)
    (hfit : (balanceOf σ dest).toNat + amt < 2 ^ 256) :
    let r := callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt]))
    slotAfter (balSlot caller) r = some (.ofNat ((balanceOf σ caller).toNat - amt))
      ∧ slotAfter (balSlot dest) r = some (.ofNat ((balanceOf σ dest).toNat + amt))
      ∧ returnData r = some (UInt256.ofNat 1).toByteArray :=
  transferMoves σ caller dest amt ha (hinj.addr_ne (by decide) hd) hle hfit

#assert_proved transferMovesBetween

set_option maxHeartbeats 4000000 in
/-- A transfer that moves the amount leaves every other slot as it was. No assumption about
keccak256 is needed. -/
theorem transferKeepsOtherSlots (σ : Storage) (caller dest : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hne : balSlot dest ≠ balSlot caller) (hle : amt ≤ (balanceOf σ caller).toNat)
    (hfit : (balanceOf σ dest).toNat + amt < 2 ^ 256) (k : UInt256) (hkc : k ≠ balSlot caller)
    (hkd : k ≠ balSlot dest) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  vc_prove

#assert_proved transferKeepsOtherSlots

/-- Every balance other than the caller's and the receiver's is unchanged, assuming keccak256 gives
different addresses different slots. -/
theorem transferKeepsOtherBalances (hinj : MappingSlotsInjective 2) (σ : Storage)
    (caller dest other : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256) (hd : dest ≠ caller)
    (hle : amt ≤ (balanceOf σ caller).toNat) (hfit : (balanceOf σ dest).toNat + amt < 2 ^ 256)
    (hoc : other ≠ caller) (hod : other ≠ dest) :
    slotAfter (balSlot other) (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some (balanceOf σ other) :=
  transferKeepsOtherSlots σ caller dest amt ha (hinj.addr_ne (by decide) hd) hle hfit _
    (hinj.addr_ne (by decide) hoc) (hinj.addr_ne (by decide) hod)

#assert_proved transferKeepsOtherBalances

/-- `totalSupply` is unchanged, assuming keccak256 gives no balance slot 1. -/
theorem transferKeepsTotalSupply (hinj : MappingSlotsInjective 2) (σ : Storage)
    (caller dest : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256) (hd : dest ≠ caller)
    (hle : amt ≤ (balanceOf σ caller).toNat) (hfit : (balanceOf σ dest).toNat + amt < 2 ^ 256) :
    slotAfter (.ofNat 1) (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some ((σ.find? (.ofNat 1)).getD (.ofNat 0)) :=
  transferKeepsOtherSlots σ caller dest amt ha (hinj.addr_ne (by decide) hd) hle hfit _
    (balSlot_ne_totalSupply hinj caller).symm (balSlot_ne_totalSupply hinj dest).symm

#assert_proved transferKeepsTotalSupply

/-! ## A transfer to oneself -/

set_option maxHeartbeats 4000000 in
/-- With enough balance, a transfer to oneself returns `true` and leaves the balance as it was. -/
theorem transferToSelfKeeps (σ : Storage) (caller : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256)
    (hle : amt ≤ (balanceOf σ caller).toNat) :
    let r := callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt]))
    slotAfter (balSlot caller) r = some (balanceOf σ caller)
      ∧ returnData r = some (UInt256.ofNat 1).toByteArray := by
  vc_prove

#assert_proved transferToSelfKeeps

set_option maxHeartbeats 4000000 in
/-- With enough balance, a transfer to oneself leaves every slot other than the caller's balance as
it was; with `transferToSelfKeeps`, it changes no slot at all. -/
theorem transferToSelfKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hle : amt ≤ (balanceOf σ caller).toNat) (k : UInt256) (hk : k ≠ balSlot caller) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  vc_prove

#assert_proved transferToSelfKeepsOtherSlots

/-! ## Transfers that revert -/

/-- With less than `amount`, the call reverts with `Error("insufficient balance")`. -/
theorem transferInsufficientReverts (σ : Storage) (caller dest : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hlt : (balanceOf σ caller).toNat < amt) :
    revertData (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some (errorData (utf8 "insufficient balance")) := by
  vc_prove

#assert_proved transferInsufficientReverts

/-- When the receiver's balance would overflow, the call reverts with `Panic(0x11)`. -/
theorem transferReceiverOverflowPanics (σ : Storage) (caller dest : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hne : balSlot dest ≠ balSlot caller) (hle : amt ≤ (balanceOf σ caller).toNat)
    (hover : 2 ^ 256 ≤ (balanceOf σ dest).toNat + amt) :
    revertData (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some (panicData panicOverflow) := by
  vc_prove

#assert_proved transferReceiverOverflowPanics

/-- `transfer` is not payable: any `msg.value ≠ 0` reverts. -/
theorem transferValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (dest amt : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tokenCode σ caller value (calldataOf selTransfer [dest, amt]))) = true := by
  vc_prove

#assert_proved transferValueReverts

/-- An argument word with a non-zero bit above bit 159 is not an address: the call reverts. -/
theorem transferDirtyAddressReverts (σ : Storage) (caller : AccountAddress) (n amt : Nat)
    (hn : n < 2 ^ 256) (hd : 2 ^ 160 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [n, amt]))) = true := by
  vc_prove

#assert_proved transferDirtyAddressReverts

/-! ## Control: the mutant -/

set_option maxHeartbeats 4000000 in
/-- In `TokenBuggy`, a transfer to oneself adds `amount` to the balance. -/
theorem mutantSelfTransferMints (σ : Storage) (caller : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256)
    (hle : amt ≤ (balanceOf σ caller).toNat) (hfit : (balanceOf σ caller).toNat + amt < 2 ^ 256) :
    slotAfter (balSlot caller) (callDispatcher 100 .none
      (txStateWith tokenBuggyCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt])))
      = some (.ofNat ((balanceOf σ caller).toNat + amt)) := by
  vc_prove

#assert_proved mutantSelfTransferMints

end RatsolTest.Token
