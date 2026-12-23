import Ratsol.Solc.CrossCheck
import Ratsol.VC.Unfold

/-!
# Vault example: state variables and selectors

What the proofs take as given about the interface of `src/Vault.sol` in ratsol-examples: its state
variables, in declaration order, and the selector of each function they call. `lake exe crossCheck`
compares both with `solc`'s output for the contract and its mutants (`Vault.json`,
`VaultBuggy.json`, `VaultUncheckedDeposit.json`).
-/

namespace RatsolTest.Vault

open Ratsol.Abi Ratsol.Layout Ratsol.Solc

@[vc_unfold] def selBalances : Nat := 0x27e235e3
@[vc_unfold] def selWithdraw : Nat := 0x2e1a7d4d
@[vc_unfold] def selDeposit : Nat := 0xd0e30db0

/-- Vault's state variables, in declaration order. -/
def stateVars : List Decl := [⟨"balances", .mapping .address (.uint 256)⟩]

/-- The storage the proofs use: the mapping `balances` at slot 0. -/
theorem stateVars_layout :
    (layout stateVars).map (fun p => (p.name, p.slot, p.offset))
      = [("balances", 0, 0)] := by decide

/-- The facts above, for `lake exe crossCheck`: the state variables, and each selector constant with
the signature it stands for. -/
def handWritten : Expected where
  vars := stateVars
  selectors := [
    ("balances(address)", selBalances),
    ("withdraw(uint256)", selWithdraw),
    ("deposit()", selDeposit)]

end RatsolTest.Vault
