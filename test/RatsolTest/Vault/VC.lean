import RatsolTest.Vault.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# Vault example: the specification by symbolic execution

`vaultCode` meets `Vault.spec` by `vc_meets` alone (`vault_meets`), invariant included: every call
that does not revert keeps the balances adding up to what was deposited and not withdrawn, with the
ghost variables as the function updates them. The statements assume collision freedom for Vault's
mapping (`hinj : MappingSlotsInjective 1`), and the proof uses it where a slot is compared with
another: the balance of an address other than the caller is in another slot, and a write to the
caller's balance changes the sum of the balances by the same amount.

Controls: `vc_meets` fails on both mutants, and its report names the function and the path. On
`VaultBuggy`, which has no balance check in `withdraw`, a withdrawal of more than the balance does
not revert; on `VaultUncheckedDeposit`, whose `deposit` adds in an `unchecked` block, a deposit that
overflows the balance does not revert.
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

/-- `vaultCode` meets `Vault.spec`, given collision freedom for its one mapping. -/
theorem vault_meets : Meets interface vaultCode vaultSpec := by
  vc_meets

#assert_proved vault_meets

/--
error: vc_meets: could not prove that vaultBuggyCode meets the specification of Vault.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the ghost variables' values, the arguments), the invariant before the call (hinvariant), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

withdraw(uint256): when reverts_if holds, the call must revert; 1 goal left open:
hinj : MappingSlotsInjective 1
σ : Storage
caller : AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
deposited withdrawn : ℤ
amount : ℕ
hamount : amount < 2 ^ 256
hinvariant : ↑(Ratsol.Ghost.mappingSum (slotWord σ) 0) + withdrawn = deposited
hreverts_if : ¬↑value = 0 ∨ ↑(slotWord σ (mappingSlot (UInt256.ofNat 0) (UInt256.ofNat ↑caller))) < ↑amount
vc_0 : value = 0
⊢ False
-/
#guard_msgs in
example : Meets interface vaultBuggyCode vaultSpec := by
  vc_meets

/--
error: vc_meets: could not prove that vaultUncheckedDepositCode meets the specification of Vault.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the ghost variables' values, the arguments), the invariant before the call (hinvariant), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

deposit(): when reverts_if holds, the call must revert; 1 goal left open:
hinj : MappingSlotsInjective 1
σ : Storage
caller : AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
deposited withdrawn : ℤ
hinvariant : ↑(Ratsol.Ghost.mappingSum (slotWord σ) 0) + withdrawn = deposited
hreverts_if : 2 ^ 256 - 1 < ↑(slotWord σ (mappingSlot (UInt256.ofNat 0) (UInt256.ofNat ↑caller))) + ↑value
⊢ False
-/
#guard_msgs in
example : Meets interface vaultUncheckedDepositCode vaultSpec := by
  vc_meets

end RatsolTest.Vault
