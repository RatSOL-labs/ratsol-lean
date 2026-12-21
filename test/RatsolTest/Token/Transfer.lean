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

Control: `mutantSelfTransferMints` proves that in `TokenBuggy`, which reads both balances before
writing either, a transfer to oneself adds `amount` to the balance. So `transferToSelfKeeps` depends
on the receiver's balance being read after the caller's is written.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- The slot of `balanceOf[a]`. -/
def balSlot (a : AccountAddress) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a.val)

/-- `balanceOf[a]` in storage `σ` (0 if absent). -/
def balanceOf (σ : Storage) (a : AccountAddress) : UInt256 := (σ.find? (balSlot a)).getD (.ofNat 0)

/-- Under collision freedom for Token's two static slots, a balance is never in slot 1,
`totalSupply`. -/
theorem balSlot_ne_totalSupply (hinj : MappingSlotsInjective 2) (a : AccountAddress) :
    balSlot a ≠ .ofNat 1 :=
  hinj.ne_static (by decide) (by decide) a

/-- The hypothesis of the theorems below has a model, for Token's two static slots. -/
example : ∃ f, SlotsInjective f 2 := slotsInjective_satisfiable 2 (by decide)

/-! ## A transfer that moves the amount -/

set_option maxRecDepth 200000 in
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
  intro r
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hT : balanceOf σ dest = .ofNat (balanceOf σ dest).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hTlt : (balanceOf σ dest).toNat < 2 ^ 256 := (balanceOf σ dest).val.isLt
  generalize (balanceOf σ caller).toNat = b at hB hle hBlt ⊢
  generalize (balanceOf σ dest).toNat = t at hT hfit hTlt ⊢
  have htv := addr_lt dest
  have h160 : dest.val % 2 ^ 160 = dest.val := Nat.mod_eq_of_lt htv
  have h256 : dest.val % 2 ^ 256 = dest.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hlt : (b < amt) = False := eq_false (by omega)
  have hsub := sub_underflow_eq_false b amt hBlt ha hle
  have hsm : (b + (2 ^ 256 - amt)) % 2 ^ 256 = b - amt := sub_mod b amt hle hBlt
  have hdm : (b - amt) % 2 ^ 256 = b - amt := Nat.mod_eq_of_lt (by omega)
  have hnu : (b < b - amt) = False := eq_false (by omega)
  have hts : (t + amt) % 2 ^ 256 = t + amt := Nat.mod_eq_of_lt hfit
  have hov := add_overflow_eq_false t amt hTlt ha hfit
  have hm := and_addr_mod
  have hne' := Ne.symm hne
  simp only [Nat.reducePow] at h160 h256 ha' hb' ht' hsub hsm hdm hts hov hlt hm
  simp only [balanceOf, balSlot] at hB hT hne hne'
  simp only [r, slotAfter, storageAfter, returnData, callDispatcher, txStateWith, tokenCode, selTransfer,
    balSlot]
  mapping_exec [h160, h256, ha', hb', ht', hsub, hsm, hdm, hnu, hts, hov, hlt, hm,
    and_addr_of_lt dest.val htv, hB, hT, Account.find?_updateStorage_of_ne _ _ hne',
    Account.find?_updateStorage_of_ne _ _ hne, Account.getD_find?_updateStorage]
  rw [return_word_at_free_pointer _ (.ofNat dest.val) (.ofNat 0) 128 (by norm_num) (by norm_num)
    (by simp only [keccak256_memory, mstore_memory_eq, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      write_empty_64, write_words_0, write_words_32])
    (by simp only [keccak256_activeWords, mstore_activeWords, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      MachineState.M]; rfl)]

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

set_option maxRecDepth 200000 in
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
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hT : balanceOf σ dest = .ofNat (balanceOf σ dest).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hTlt : (balanceOf σ dest).toNat < 2 ^ 256 := (balanceOf σ dest).val.isLt
  generalize (balanceOf σ caller).toNat = b at hB hle hBlt
  generalize (balanceOf σ dest).toNat = t at hT hfit hTlt
  have htv := addr_lt dest
  have h160 : dest.val % 2 ^ 160 = dest.val := Nat.mod_eq_of_lt htv
  have h256 : dest.val % 2 ^ 256 = dest.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hlt : (b < amt) = False := eq_false (by omega)
  have hsub := sub_underflow_eq_false b amt hBlt ha hle
  have hsm : (b + (2 ^ 256 - amt)) % 2 ^ 256 = b - amt := sub_mod b amt hle hBlt
  have hdm : (b - amt) % 2 ^ 256 = b - amt := Nat.mod_eq_of_lt (by omega)
  have hnu : (b < b - amt) = False := eq_false (by omega)
  have hts : (t + amt) % 2 ^ 256 = t + amt := Nat.mod_eq_of_lt hfit
  have hov := add_overflow_eq_false t amt hTlt ha hfit
  have hm := and_addr_mod
  have hne' := Ne.symm hne
  simp only [Nat.reducePow] at h160 h256 ha' hb' ht' hsub hsm hdm hts hov hlt hm
  simp only [balanceOf, balSlot] at hB hT hne hne' hkc hkd
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, tokenCode, selTransfer]
  mapping_exec [h160, h256, ha', hb', ht', hsub, hsm, hdm, hnu, hts, hov, hlt, hm,
    and_addr_of_lt dest.val htv, hB, hT, Account.find?_updateStorage_of_ne _ _ hne',
    Account.find?_updateStorage_of_ne _ _ hne]
  rw [Account.find?_updateStorage_of_ne _ _ hkd, Account.find?_updateStorage_of_ne _ _ hkc]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- With enough balance, a transfer to oneself returns `true` and leaves the balance as it was. -/
theorem transferToSelfKeeps (σ : Storage) (caller : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256)
    (hle : amt ≤ (balanceOf σ caller).toNat) :
    let r := callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt]))
    slotAfter (balSlot caller) r = some (balanceOf σ caller)
      ∧ returnData r = some (UInt256.ofNat 1).toByteArray := by
  intro r
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  rw [hB]
  generalize (balanceOf σ caller).toNat = b at hB hle hBlt ⊢
  have hcv := addr_lt caller
  have h160 : caller.val % 2 ^ 160 = caller.val := Nat.mod_eq_of_lt hcv
  have h256 : caller.val % 2 ^ 256 = caller.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have hlt : (b < amt) = False := eq_false (by omega)
  have hsub := sub_underflow_eq_false b amt hBlt ha hle
  have hsm : (b + (2 ^ 256 - amt)) % 2 ^ 256 = b - amt := sub_mod b amt hle hBlt
  have hdm : (b - amt) % 2 ^ 256 = b - amt := Nat.mod_eq_of_lt (by omega)
  have hnu : (b < b - amt) = False := eq_false (by omega)
  have hback : b - amt + amt = b := Nat.sub_add_cancel hle
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h160 h256 ha' hb' hsub hsm hdm hlt hm
  simp only [balanceOf, balSlot] at hB
  simp only [r, slotAfter, storageAfter, returnData, callDispatcher, txStateWith, tokenCode, selTransfer,
    balSlot]
  mapping_exec [h160, h256, ha', hb', hsub, hsm, hdm, hnu, hback, hlt, hm, and_addr_of_lt caller.val hcv, hB,
    Account.getD_find?_updateStorage]
  rw [return_word_at_free_pointer _ (.ofNat caller.val) (.ofNat 0) 128 (by norm_num) (by norm_num)
    (by simp only [keccak256_memory, mstore_memory_eq, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      write_empty_64, write_words_0, write_words_32])
    (by simp only [keccak256_activeWords, mstore_activeWords, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      MachineState.M]; rfl)]

#assert_proved transferToSelfKeeps

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- With enough balance, a transfer to oneself leaves every slot other than the caller's balance as
it was; with `transferToSelfKeeps`, it changes no slot at all. -/
theorem transferToSelfKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hle : amt ≤ (balanceOf σ caller).toNat) (k : UInt256) (hk : k ≠ balSlot caller) :
    slotAfter k (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt])))
      = some ((σ.find? k).getD (.ofNat 0)) := by
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  generalize (balanceOf σ caller).toNat = b at hB hle hBlt
  have hcv := addr_lt caller
  have h160 : caller.val % 2 ^ 160 = caller.val := Nat.mod_eq_of_lt hcv
  have h256 : caller.val % 2 ^ 256 = caller.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have hlt : (b < amt) = False := eq_false (by omega)
  have hsub := sub_underflow_eq_false b amt hBlt ha hle
  have hsm : (b + (2 ^ 256 - amt)) % 2 ^ 256 = b - amt := sub_mod b amt hle hBlt
  have hdm : (b - amt) % 2 ^ 256 = b - amt := Nat.mod_eq_of_lt (by omega)
  have hnu : (b < b - amt) = False := eq_false (by omega)
  have hback : b - amt + amt = b := Nat.sub_add_cancel hle
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h160 h256 ha' hb' hsub hsm hdm hlt hm
  simp only [balanceOf, balSlot] at hB hk
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, tokenCode, selTransfer]
  mapping_exec [h160, h256, ha', hb', hsub, hsm, hdm, hnu, hback, hlt, hm, and_addr_of_lt caller.val hcv, hB,
    Account.getD_find?_updateStorage]
  rw [Account.find?_updateStorage_of_ne _ _ hk, Account.find?_updateStorage_of_ne _ _ hk]

#assert_proved transferToSelfKeepsOtherSlots

/-! ## Transfers that revert -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- With less than `amount`, the call reverts with `Error("insufficient balance")`. -/
theorem transferInsufficientReverts (σ : Storage) (caller dest : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hlt : (balanceOf σ caller).toNat < amt) :
    revertData (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some (errorData (utf8 "insufficient balance")) := by
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  generalize (balanceOf σ caller).toNat = b at hB hlt hBlt
  have htv := addr_lt dest
  have h160 : dest.val % 2 ^ 160 = dest.val := Nat.mod_eq_of_lt htv
  have h256 : dest.val % 2 ^ 256 = dest.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have hlt' : (b < amt) = True := eq_true hlt
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h160 h256 ha' hb' hm
  simp only [balanceOf, balSlot] at hB
  simp only [revertData, callDispatcher, txStateWith, tokenCode, selTransfer]
  mapping_exec [h160, h256, ha', hb', hlt', hm, and_addr_of_lt dest.val htv, hB]
  -- The selector word `shl(229, 4594637)` and the message word, as `yul_exec` leaves them.
  rw [show (3963877391197344453575983046348115674221700746820753546331534351508065746944 : Nat)
      = errorSelector * 2 ^ 224 from rfl,
    error_H_return_at_free_pointer _ (.ofNat caller.val) (.ofNat 0) 128 20 _ (by norm_num)
      (by simp only [keccak256_memory, mstore_memory_eq, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        write_empty_64, write_words_0, write_words_32])
      (by simp only [keccak256_activeWords, mstore_activeWords, toNat_ofNat, Nat.reducePow, Nat.reduceMod,
        MachineState.M]; rfl)]
  decide

#assert_proved transferInsufficientReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- When the receiver's balance would overflow, the call reverts with `Panic(0x11)`. -/
theorem transferReceiverOverflowPanics (σ : Storage) (caller dest : AccountAddress) (amt : Nat)
    (ha : amt < 2 ^ 256) (hne : balSlot dest ≠ balSlot caller) (hle : amt ≤ (balanceOf σ caller).toNat)
    (hover : 2 ^ 256 ≤ (balanceOf σ dest).toNat + amt) :
    revertData (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [dest.val, amt])))
      = some (panicData panicOverflow) := by
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hT : balanceOf σ dest = .ofNat (balanceOf σ dest).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  have hTlt : (balanceOf σ dest).toNat < 2 ^ 256 := (balanceOf σ dest).val.isLt
  generalize (balanceOf σ caller).toNat = b at hB hle hBlt
  generalize (balanceOf σ dest).toNat = t at hT hover hTlt
  have htv := addr_lt dest
  have h160 : dest.val % 2 ^ 160 = dest.val := Nat.mod_eq_of_lt htv
  have h256 : dest.val % 2 ^ 256 = dest.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hlt : (b < amt) = False := eq_false (by omega)
  have hsub := sub_underflow_eq_false b amt hBlt ha hle
  have hsm : (b + (2 ^ 256 - amt)) % 2 ^ 256 = b - amt := sub_mod b amt hle hBlt
  have hdm : (b - amt) % 2 ^ 256 = b - amt := Nat.mod_eq_of_lt (by omega)
  have hnu : (b < b - amt) = False := eq_false (by omega)
  have hov := add_overflow_eq_true t amt hTlt ha hover
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h160 h256 ha' hb' ht' hsub hsm hdm hov hlt hm
  simp only [balanceOf, balSlot] at hB hT hne
  simp only [revertData, callDispatcher, txStateWith, tokenCode, selTransfer]
  mapping_exec [h160, h256, ha', hb', ht', hsub, hsm, hdm, hnu, hov, hlt, hm,
    and_addr_of_lt dest.val htv, hB, hT, Account.find?_updateStorage_of_ne _ _ hne]
  -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
  rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
      = panicSelector * 2 ^ 224 from rfl]
  exact panic_H_return _ panicOverflow

#assert_proved transferReceiverOverflowPanics

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `transfer` is not payable: any `msg.value ≠ 0` reverts. -/
theorem transferValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (dest amt : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tokenCode σ caller value (calldataOf selTransfer [dest, amt]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, tokenCode, selTransfer]
  yul_exec [hv]

#assert_proved transferValueReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- An argument word with a non-zero bit above bit 159 is not an address: the call reverts. -/
theorem transferDirtyAddressReverts (σ : Storage) (caller : AccountAddress) (n amt : Nat)
    (hn : n < 2 ^ 256) (hd : 2 ^ 160 ≤ n) :
    callReverted (callDispatcher 100 .none
      (txStateWith tokenCode σ caller ⟨0⟩ (calldataOf selTransfer [n, amt]))) = true := by
  have h256 : n % 2 ^ 256 = n := Nat.mod_eq_of_lt hn
  have hm := and_addr_mod
  have hdirty : (n = n % 2 ^ 160) = False :=
    eq_false fun h => absurd (h ▸ Nat.mod_lt n (by decide) : n < 2 ^ 160) (by omega)
  simp only [Nat.reducePow] at h256 hm hdirty
  simp only [callReverted, callDispatcher, txStateWith, tokenCode, selTransfer]
  yul_exec [h256, hm, hdirty]

#assert_proved transferDirtyAddressReverts

/-! ## Control: the mutant -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- In `TokenBuggy`, a transfer to oneself adds `amount` to the balance. -/
theorem mutantSelfTransferMints (σ : Storage) (caller : AccountAddress) (amt : Nat) (ha : amt < 2 ^ 256)
    (hle : amt ≤ (balanceOf σ caller).toNat) (hfit : (balanceOf σ caller).toNat + amt < 2 ^ 256) :
    slotAfter (balSlot caller) (callDispatcher 100 .none
      (txStateWith tokenBuggyCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt])))
      = some (.ofNat ((balanceOf σ caller).toNat + amt)) := by
  have hB : balanceOf σ caller = .ofNat (balanceOf σ caller).toNat := (ofNat_toNat _).symm
  have hBlt : (balanceOf σ caller).toNat < 2 ^ 256 := (balanceOf σ caller).val.isLt
  generalize (balanceOf σ caller).toNat = b at hB hle hfit hBlt ⊢
  have hcv := addr_lt caller
  have h160 : caller.val % 2 ^ 160 = caller.val := Nat.mod_eq_of_lt hcv
  have h256 : caller.val % 2 ^ 256 = caller.val := Nat.mod_eq_of_lt (by omega)
  have ha' : amt % 2 ^ 256 = amt := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 256 = b := Nat.mod_eq_of_lt hBlt
  have hlt : (b < amt) = False := eq_false (by omega)
  have hsub := sub_underflow_eq_false b amt hBlt ha hle
  have hsm : (b + (2 ^ 256 - amt)) % 2 ^ 256 = b - amt := sub_mod b amt hle hBlt
  have hdm : (b - amt) % 2 ^ 256 = b - amt := Nat.mod_eq_of_lt (by omega)
  have hnu : (b < b - amt) = False := eq_false (by omega)
  have hbs : (b + amt) % 2 ^ 256 = b + amt := Nat.mod_eq_of_lt hfit
  have hov := add_overflow_eq_false b amt hBlt ha hfit
  have hm := and_addr_mod
  simp only [Nat.reducePow] at h160 h256 ha' hb' hsub hsm hdm hbs hov hlt hm
  simp only [balanceOf, balSlot] at hB
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, tokenBuggyCode, selTransfer, balSlot]
  mapping_exec [h160, h256, ha', hb', hsub, hsm, hdm, hnu, hbs, hov, hlt, hm, and_addr_of_lt caller.val hcv,
    hB, Account.getD_find?_updateStorage]

#assert_proved mutantSelfTransferMints

end RatsolTest.Token
