import RatsolTest.Token.Getters
import RatsolTest.Token.Transfer
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Token example: the specification

`Token.spec` is a snapshot of `spec/Token.spec` in ratsol-examples. The kernel checks that its
translation is exactly the statements written out below (`tokenSpec_translate`), one per function:

- `transferStatement`: `transfer(to, amount)` reverts exactly when `msg.value ≠ 0`, the caller's
  balance is below `amount`, or the receiver is another address whose balance would pass
  `2^256 - 1`. Otherwise it returns `true`; it moves `amount` from the caller to another receiver, and
  a transfer to oneself leaves the balance as it was; no other balance, and not `totalSupply`, changes;
- `balanceOfStatement`, `totalSupplyStatement`: each getter reverts exactly when `msg.value ≠ 0`, and
  otherwise returns its variable and changes nothing.

Each statement assumes `MappingSlotsInjective 2`, collision freedom for Token's two slots. They are
proved from the theorems of `Transfer.lean` and `Getters.lean`, so `tokenCode` meets the
specification (`token_meets`).

Control: `tokenBuggy_fails` proves that `TokenBuggy`, which reads both balances before writing
either, does not meet the same specification: a transfer to oneself mints
(`mutantSelfTransferMints`).
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Token.spec` in ratsol-examples. -/
def tokenSpec : String := include_str "Token.spec"

/-- What the specification is checked against: Token's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface := ⟨"Token", handWritten.vars, handWritten.selectors⟩

/-- `balanceOf[a]` in storage `σ`. -/
abbrev balIn (σ : Storage) (a : Nat) : Nat := slotWord σ (mappingSlot (.ofNat 0) (.ofNat a))
/-- `totalSupply` in storage `σ`. -/
abbrev supplyIn (σ : Storage) : Nat := slotWord σ (.ofNat 1)

/-- When `transfer(dest, amount)` must revert. (`to`, the name in the specification, is a keyword in
Lean.) -/
abbrev TransferReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (dest amount : Nat) : Prop :=
  (value.toNat : Int) ≠ 0 ∨ (balIn σ caller.val : Int) < amount ∨
    (dest : Int) ≠ caller.val ∧ (2 ^ 256 - 1 : Int) < balIn σ dest + amount

/-- What the specification asks of `transfer(address,uint256)`. -/
def transferStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 2 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (dest : Nat),
    dest < 2 ^ 160 → ∀ amount : Nat, amount < 2 ^ 256 →
    let r := call code σ caller value selTransfer [dest, amount]
    (TransferReverts σ caller value dest amount → callReverted r = true) ∧
    (¬TransferReverts σ caller value dest amount →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          ((dest : Int) ≠ caller.val →
              (balIn σ' caller.val : Int) = balIn σ caller.val - amount ∧ (balIn σ' dest : Int) = balIn σ dest + amount) ∧
          ((dest : Int) = caller.val → (balIn σ' caller.val : Int) = balIn σ caller.val) ∧
          (∀ b : Nat, b < 2 ^ 160 → (b : Int) ≠ caller.val ∧ (b : Int) ≠ dest → (balIn σ' b : Int) = balIn σ b) ∧
          (supplyIn σ' : Int) = supplyIn σ ∧ (res : Int) ≠ 0)

/-- The getters change nothing: `totalSupply` and every balance are as before. -/
abbrev Unchanged (σ σ' : Storage) : Prop :=
  (supplyIn σ' : Int) = supplyIn σ ∧ ∀ b : Nat, b < 2 ^ 160 → (balIn σ' b : Int) = balIn σ b

/-- What the specification asks of `balanceOf(address)`. -/
def balanceOfStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 2 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (a : Nat),
    a < 2 ^ 160 →
    let r := call code σ caller value selBalanceOf [a]
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = balIn σ' a ∧ Unchanged σ σ')

/-- What the specification asks of `totalSupply()`. -/
def totalSupplyStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 2 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value selTotalSupply []
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = supplyIn σ' ∧ Unchanged σ σ')

/-- The translation of the specification is exactly the three statements above, for any code. -/
theorem tokenSpec_translate (code : YulContract) :
    translate interface code tokenSpec
      = .ok [("transfer(address,uint256)", transferStatement code),
          ("balanceOf(address)", balanceOfStatement code), ("totalSupply()", totalSupplyStatement code)] := by
  kernel_rfl

/-- The balance as the theorems read it is the balance as the specification reads it. -/
theorem balanceOf_toNat (σ : Storage) (a : AccountAddress) : (balanceOf σ a).toNat = balIn σ a.val := rfl

/-- `transfer`, from the theorems of `Transfer.lean`: the reverting cases, `transferMovesBetween` and
what it keeps for a receiver other than the caller, `transferToSelfKeeps` and
`transferToSelfKeepsOtherSlots` for the caller itself. -/
theorem transfer_meets : transferStatement tokenCode := by
  intro hinj σ caller value d hd amt ha
  have hb : balIn σ caller.val < 2 ^ 256 := slotWord_lt _ _
  have hbd : balIn σ d < 2 ^ 256 := slotWord_lt _ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hv : value = ⟨0⟩
    · subst hv
      by_cases hle : amt ≤ (balanceOf σ caller).toNat
      · rcases h with h | h | ⟨hne, hov⟩
        · exact absurd rfl h
        · rw [balanceOf_toNat] at hle; omega
        · exact callReverted_of_revertData (transferReceiverOverflowPanics σ caller (addrOf d hd) amt ha
            (hinj.addr_ne (by decide) (addrOf_ne hd hne)) hle (by rw [balanceOf_toNat]; simp only [addrOf_val]; omega))
      · exact callReverted_of_revertData (transferInsufficientReverts σ caller (addrOf d hd) amt ha (by omega))
    · exact transferValueReverts σ caller value d amt hv
  · simp only [TransferReverts, not_or, not_and, not_lt] at h
    obtain ⟨hv, hle, hfit⟩ := h
    have hv' := value_eq_zero hv
    subst hv'
    have hle' : amt ≤ (balanceOf σ caller).toNat := by rw [balanceOf_toNat]; omega
    by_cases hself : (d : Int) = caller.val
    · have hdc : d = caller.val := by omega
      subst hdc
      obtain ⟨h1, h3⟩ := transferToSelfKeeps σ caller amt ha hle'
      have keep := transferToSelfKeepsOtherSlots σ caller amt ha hle'
      obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter h1
      refine ⟨σ', hσ', 1, by decide, h3, fun h => absurd hself h, fun _ => ?_, fun b hb' hbn => ?_, ?_, by decide⟩
      · show (slotWord σ' (balSlot caller) : Int) = _
        rw [slotWord_of_slotAfter hσ' h1]; rfl
      · exact entry_kept hσ' 0 (· ≠ caller) (fun o ho => keep _ (hinj.addr_ne (by decide) ho)) b hb'
          (addrOf_ne hb' hbn.1)
      · show (slotWord σ' (.ofNat 1) : Int) = _
        rw [slotWord_of_slotAfter hσ' (keep _ (balSlot_ne_totalSupply hinj caller).symm)]; rfl
    · have hdc : addrOf d hd ≠ caller := addrOf_ne hd hself
      have hfit' : (balanceOf σ (addrOf d hd)).toNat + amt < 2 ^ 256 := by
        have := hfit hself; rw [balanceOf_toNat]; simp only [addrOf_val]; omega
      obtain ⟨h1, h2, h3⟩ := transferMovesBetween hinj σ caller (addrOf d hd) amt ha hdc hle' hfit'
      obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter h1
      refine ⟨σ', hσ', 1, by decide, h3, fun _ => ⟨?_, ?_⟩, fun h => absurd h hself, fun b hb' hbn => ?_, ?_,
        by decide⟩
      · show (slotWord σ' (balSlot caller) : Int) = _
        rw [slotWord_of_slotAfter hσ' h1, toNat_ofNat_lt (by rw [balanceOf_toNat]; omega), balanceOf_toNat]; omega
      · show (slotWord σ' (balSlot (addrOf d hd)) : Int) = _
        rw [slotWord_of_slotAfter hσ' h2, toNat_ofNat_lt hfit', balanceOf_toNat]; push_cast; rfl
      · exact entry_kept hσ' 0 (fun o => o ≠ caller ∧ o ≠ addrOf d hd)
          (fun o ho => transferKeepsOtherBalances hinj σ caller (addrOf d hd) o amt ha hdc hle' hfit' ho.1 ho.2) b hb'
          ⟨addrOf_ne hb' hbn.1, addrOf_ne hb' hbn.2⟩
      · show (slotWord σ' (.ofNat 1) : Int) = _
        rw [slotWord_of_slotAfter hσ' (transferKeepsTotalSupply hinj σ caller (addrOf d hd) amt ha hdc hle' hfit')]
        rfl

/-- The getters, from the theorems of `Getters.lean`. -/
theorem balanceOf_meets : balanceOfStatement tokenCode := by
  intro _ σ caller value a ha
  refine ⟨fun hv => dispatcherBalanceOfGetterValueReverts σ caller value a (value_ne_zero hv), fun hv => ?_⟩
  have hv' := value_eq_zero hv
  subst hv'
  exact ⟨σ, dispatcherBalanceOfGetterKeeps σ caller a ha, _, slotWord_lt _ _,
    returnData_slotWord (dispatcherBalanceOfGetter σ caller a ha), rfl, rfl, fun _ _ => rfl⟩

theorem totalSupply_meets : totalSupplyStatement tokenCode := by
  intro _ σ caller value
  refine ⟨fun hv => dispatcherTotalSupplyGetterValueReverts σ caller value (value_ne_zero hv), fun hv => ?_⟩
  have hv' := value_eq_zero hv
  subst hv'
  exact ⟨σ, dispatcherTotalSupplyGetterKeeps σ caller, _, slotWord_lt _ _,
    returnData_slotWord (dispatcherTotalSupplyGetter σ caller), rfl, rfl, fun _ _ => rfl⟩

set_option maxRecDepth 100000 in
/-- `tokenCode` meets `Token.spec`, given collision freedom for its slots. -/
theorem token_meets : Meets interface tokenCode tokenSpec :=
  meets_of_translate (tokenSpec_translate tokenCode) (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨transfer_meets, balanceOf_meets, totalSupply_meets⟩)

#assert_proved token_meets

set_option maxRecDepth 100000 in
/-- `TokenBuggy` does not: with a balance of 1, transferring 1 to oneself should keep the balance but
raises it to 2. -/
theorem tokenBuggy_fails (hinj : MappingSlotsInjective 2) : ¬ Meets interface tokenBuggyCode tokenSpec := by
  refine not_meets_of_translate (tokenSpec_translate tokenBuggyCode)
    (t := ("transfer(address,uint256)", transferStatement tokenBuggyCode)) (by simp) fun h => ?_
  obtain ⟨σ, hσ⟩ : ∃ σ : Storage, balanceOf σ 0 = .ofNat 1 :=
    ⟨(∅ : Storage).insert (balSlot 0) (.ofNat 1), by simp [balanceOf, RBTree.RBMap.find?_insert]⟩
  have hb : balIn σ (0 : AccountAddress).val = 1 := by rw [← balanceOf_toNat, hσ]; rfl
  have hm := mutantSelfTransferMints σ 0 1 (by decide) (by rw [hσ]; decide) (by rw [hσ]; decide)
  obtain ⟨σ', hσ', res, -, -, -, hself, -⟩ := (h hinj σ 0 ⟨0⟩ 0 (by decide) 1 (by decide)).2 (by
    rintro (h | h | ⟨h, -⟩)
    · exact h rfl
    · rw [hb] at h; omega
    · exact h rfl)
  have h1 := hself rfl
  rw [show balIn σ' (0 : AccountAddress).val = slotWord σ' (balSlot 0) from rfl, slotWord_of_slotAfter hσ' hm,
    hσ, hb] at h1
  exact absurd h1 (by decide)

#assert_proved tokenBuggy_fails

end RatsolTest.Token
