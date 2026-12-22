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

Each statement assumes `MappingSlotsInjective 2`, collision freedom for Token's two slots.
`tokenCode` meets the specification by symbolic execution (`token_meets`, in `VC.lean`).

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
