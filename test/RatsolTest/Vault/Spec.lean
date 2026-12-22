import RatsolTest.Vault.Deposit
import Ratsol.Spec.Lemmas
import Ratsol.Tactic.KernelRfl

/-!
# Vault example: the specification

`Vault.spec` is a snapshot of `spec/Vault.spec` in ratsol-examples. The kernel checks that its
translation is exactly the statements written out below (`vaultSpec_translate`), one per function:

- `depositStatement`: `deposit()` reverts exactly when the caller's balance plus `msg.value` would
  pass `2^256 - 1`, and otherwise adds `msg.value` to it and changes no other balance;
- `withdrawStatement`: `withdraw(amount)` reverts exactly when `msg.value ≠ 0` or the caller's balance
  is below `amount`, and otherwise subtracts `amount` from it and changes no other balance;
- `balancesStatement`: `balances(a)` reverts exactly when `msg.value ≠ 0`, and otherwise returns `a`'s
  balance and changes no balance.

Since Vault has a mapping, each statement assumes `MappingSlotsInjective 1`, the collision freedom of
its slots. `vaultCode` meets the specification by symbolic execution (`vault_meets`, in `VC.lean`).

Controls: `vaultBuggy_fails` and `vaultUncheckedDeposit_fails` prove that the two mutants do not meet
the same specification: with the balance check of `withdraw` removed, withdrawing more than the
balance succeeds (`mutantWithdrawTooMuchWraps`); with `deposit` in an `unchecked` block, an overflowing
deposit succeeds (`mutantDepositOverflowWraps`). Both assume the same hypothesis, which the
specification's statements carry.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- The specification, from `spec/Vault.spec` in ratsol-examples. -/
def vaultSpec : String := include_str "Vault.spec"

/-- What the specification is checked against: Vault's name, state variables and selectors, which
`lake exe crossCheck` compares with `solc`'s output. -/
def interface : Interface := ⟨"Vault", handWritten.vars, handWritten.selectors⟩

/-- `balances[a]` in storage `σ`. -/
abbrev balIn (σ : Storage) (a : Nat) : Nat := slotWord σ (mappingSlot (.ofNat 0) (.ofNat a))

/-- The balances other than `a`'s are the same in `σ'` as in `σ`. -/
abbrev OthersKept (σ σ' : Storage) (a : Nat) : Prop :=
  ∀ b : Nat, b < 2 ^ 160 → (b : Int) ≠ a → (balIn σ' b : Int) = balIn σ b

/-- What the specification asks of `deposit()`. -/
def depositStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 1 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256),
    let r := call code σ caller value selDeposit []
    ((2 ^ 256 - 1 : Int) < balIn σ caller.val + value.toNat → callReverted r = true) ∧
    (¬(2 ^ 256 - 1 : Int) < balIn σ caller.val + value.toNat →
      ∃ σ', storageAfter r = some σ' ∧
        (balIn σ' caller.val : Int) = balIn σ caller.val + value.toNat ∧ OthersKept σ σ' caller.val)

/-- What the specification asks of `withdraw(uint256)`. -/
def withdrawStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 1 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (amount : Nat),
    amount < 2 ^ 256 →
    let r := call code σ caller value selWithdraw [amount]
    ((value.toNat : Int) ≠ 0 ∨ (balIn σ caller.val : Int) < amount → callReverted r = true) ∧
    (¬((value.toNat : Int) ≠ 0 ∨ (balIn σ caller.val : Int) < amount) →
      ∃ σ', storageAfter r = some σ' ∧
        (balIn σ' caller.val : Int) = balIn σ caller.val - amount ∧ OthersKept σ σ' caller.val)

/-- What the specification asks of `balances(address)`. -/
def balancesStatement (code : YulContract) : Prop :=
  MappingSlotsInjective 1 → ∀ (σ : Storage) (caller : AccountAddress) (value : UInt256) (a : Nat),
    a < 2 ^ 160 →
    let r := call code σ caller value selBalances [a]
    ((value.toNat : Int) ≠ 0 → callReverted r = true) ∧
    (¬(value.toNat : Int) ≠ 0 →
      ∃ σ', storageAfter r = some σ' ∧
        ∃ res, res < 2 ^ 256 ∧ returnData r = some (UInt256.ofNat res).toByteArray ∧
          (res : Int) = balIn σ' a ∧ ∀ b : Nat, b < 2 ^ 160 → (balIn σ' b : Int) = balIn σ b)

/-- The translation of the specification is exactly the three statements above, for any code. -/
theorem vaultSpec_translate (code : YulContract) :
    translate interface code vaultSpec
      = .ok [("deposit()", depositStatement code), ("withdraw(uint256)", withdrawStatement code),
          ("balances(address)", balancesStatement code)] := by
  kernel_rfl

/-- The balance as the theorems read it is the balance as the specification reads it. -/
theorem balanceOf_toNat (σ : Storage) (a : AccountAddress) : (balanceOf σ a).toNat = balIn σ a.val := rfl

set_option maxRecDepth 100000 in
/-- `VaultBuggy` does not: from an empty storage, withdrawing 1 should revert but succeeds. -/
theorem vaultBuggy_fails (hinj : MappingSlotsInjective 1) : ¬ Meets interface vaultBuggyCode vaultSpec := by
  refine not_meets_of_translate (vaultSpec_translate vaultBuggyCode)
    (t := ("withdraw(uint256)", withdrawStatement vaultBuggyCode)) (by simp) fun h => ?_
  have hrev := (h hinj ∅ 0 ⟨0⟩ 1 (by decide)).1 (Or.inr (by simp [balIn]))
  have hm := mutantWithdrawTooMuchWraps ∅ 0 1 (by decide) (by simp [balanceOf]; decide)
  obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter hm
  have := callReverted_of_storageAfter hσ'
  simp only [Ratsol.Spec.call] at hrev
  rw [hrev] at this
  exact Bool.noConfusion this

#assert_proved vaultBuggy_fails

set_option maxRecDepth 100000 in
/-- `VaultUncheckedDeposit` does not: with a balance of 1, depositing `2^256 - 1` should revert but
succeeds. -/
theorem vaultUncheckedDeposit_fails (hinj : MappingSlotsInjective 1) :
    ¬ Meets interface vaultUncheckedDepositCode vaultSpec := by
  refine not_meets_of_translate (vaultSpec_translate vaultUncheckedDepositCode)
    (t := ("deposit()", depositStatement vaultUncheckedDepositCode)) (by simp) fun h => ?_
  obtain ⟨σ, hσ⟩ : ∃ σ : Storage, balanceOf σ 0 = .ofNat 1 :=
    ⟨(∅ : Storage).insert (mappingSlot (.ofNat 0) (.ofNat (0 : AccountAddress).val)) (.ofNat 1),
      by simp [balanceOf, RBTree.RBMap.find?_insert]⟩
  obtain ⟨value, hval⟩ : ∃ value : UInt256, value.toNat = 2 ^ 256 - 1 := ⟨.ofNat (2 ^ 256 - 1), toNat_ofNat_lt (by norm_num)⟩
  have hsum : (balanceOf σ 0).toNat + value.toNat = 2 ^ 256 := by
    rw [hσ, hval, toNat_ofNat_lt (by norm_num)]; norm_num
  have hrev := (h hinj σ 0 value).1 (by
    rw [← balanceOf_toNat]
    omega)
  obtain ⟨σ', hσ', -⟩ := storageAfter_of_slotAfter (mutantDepositOverflowWraps σ 0 value (by omega))
  have := callReverted_of_storageAfter hσ'
  simp only [Ratsol.Spec.call] at hrev
  rw [hrev] at this
  exact Bool.noConfusion this

#assert_proved vaultUncheckedDeposit_fails

end RatsolTest.Vault
