import RatsolTest.Vault.Code
import RatsolTest.Vault.Spec
import Ratsol

/-!
# Vault example: the deployment

Vault has no constructor: its creation code only checks that no value is sent and returns the
runtime object. The theorems run it (`vaultCreation`, read from the same `irOptimized` snapshot as
the runtime code) on `solc`'s creation bytecode, for any caller: the deployment
`Ratsol.Yul.deployStateWith` describes.

- `vaultDeployCode`: without value, the creation code returns exactly `solc`'s runtime bytecode
  (`vaultRuntimeBytes`), the code the account holds afterwards.
- `vaultDeployStorage`: without value, the storage afterwards is empty: every balance starts at 0.
- `vaultDeployValueReverts`: with any value, the deployment reverts (the default constructor is not
  payable).
- `vaultDeployEstablishes`: the deployment establishes the invariant of `Vault.spec`, that the
  balances are what was deposited and not withdrawn, with both ghost variables at 0: by
  `vaultDeployValueReverts` a deployment that ends normally had no value, and by
  `vaultDeployStorage` it leaves the empty storage, where every balance is 0.
- `vaultDeploymentEstablishes`: the same about the deployment that `solc`'s output gives
  (`DeploymentEstablishes`), with the statement that every deployment ends normally or reverts. It
  is proved by `vc_deployment` alone and uses nothing else in this file.

`datasize` and `dataoffset` read the numbers `vaultObjects` gives; that they are the ones
`Ratsol.Yul.solcObjects` takes from `solc`'s bytecode is checked by the kernel (`vaultObjects_read`).
-/

namespace RatsolTest.Vault

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- The data objects of Vault's creation code: `Vault_42` is the whole creation bytecode, and
    `Vault_42_deployed`, the runtime object, its last 279 bytes. -/
def vaultObjects : List DataObject :=
  [⟨.ofNat (0x5661756c745f3432 * 2 ^ 192), .ofNat 0, .ofNat 305⟩,
   ⟨.ofNat (0x5661756c745f34325f6465706c6f796564 * 2 ^ 120), .ofNat 26, .ofNat 279⟩]

theorem vaultObjects_read :
    solcObjects vaultYul vaultCreationBytes vaultRuntimeBytes = .ok vaultObjects := by kernel_rfl

theorem vaultCreationBytes_size : vaultCreationBytes.size = 305 := by kernel_rfl

theorem vaultRuntimeBytes_size : vaultRuntimeBytes.size = 279 := by kernel_rfl

/-- The runtime object is the end of the creation bytecode. -/
theorem vaultRuntimeBytes_extract : vaultCreationBytes.extract 26 305 = vaultRuntimeBytes := by
  kernel_rfl

/-- Vault deployed by `caller` with `value` wei. -/
def vaultDeploy (caller : AccountAddress) (value : UInt256) :
    Except Yul.Exception (Yul.State × List EvmYul.Literal) :=
  callDispatcher 100 .none (deployStateWith vaultCreation vaultCreationBytes vaultObjects caller value)

/-- The creation code returns exactly `solc`'s runtime bytecode. -/
theorem vaultDeployCode (caller : AccountAddress) :
    deployedCode (vaultDeploy caller ⟨0⟩) = some vaultRuntimeBytes := by
  simp only [deployedCode, vaultDeploy, deployStateWith, vaultObjects]
  rw [vaultCreation.eq_def]
  deploy_exec [vaultCreationBytes_size]
  have hc := vaultCreationBytes_size
  have h3 : ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
      ++ (UInt256.ofNat 128).toByteArray).size = 96 := size_three_words _ _ _
  -- `codecopy(128, 26, 279)`: the runtime object, then `return(128, 279)`
  rw [evmReturn_H_return, mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64,
    show (UInt256.ofNat 128).toNat = 128 from rfl, show (UInt256.ofNat 279).toNat = 279 from rfl,
    write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega), vaultRuntimeBytes_extract,
    readWithPadding_append_ge _ _ _ _ (by rw [ByteArray.size_append, size_zeroesNat]; omega),
    ByteArray.size_append, h3, size_zeroesNat, show 128 - (96 + (128 - 96)) = 0 by rfl,
    show 279 = vaultRuntimeBytes.size from vaultRuntimeBytes_size.symm]
  exact readWithPadding_self _ (by rw [vaultRuntimeBytes_size]; decide)

#assert_proved vaultDeployCode

/-- The storage after the deployment is empty. -/
theorem vaultDeployStorage (caller : AccountAddress) :
    storageAfter (vaultDeploy caller ⟨0⟩) = some ∅ := by
  simp only [storageAfter, vaultDeploy, deployStateWith, vaultObjects]
  rw [vaultCreation.eq_def]
  deploy_exec [vaultCreationBytes_size]

#assert_proved vaultDeployStorage

/-- The default constructor is not payable: any value reverts. -/
theorem vaultDeployValueReverts (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (vaultDeploy caller value) = true := by
  simp only [vaultDeploy, deployStateWith]
  vc_prove

#assert_proved vaultDeployValueReverts

/-- The deployment establishes the invariant of `Vault.spec`. -/
theorem vaultDeployEstablishes :
    Ratsol.Spec.Establishes interface [] (fun caller value _ => vaultDeploy caller value) vaultSpec := by
  establishes_goal
  intro _ caller value σ hσ
  -- a deployment with a value reverts, so it leaves no storage
  have hv : value = ⟨0⟩ := by
    by_contra hv
    have h := vaultDeployValueReverts caller value hv
    rw [Ratsol.Spec.callReverted_of_storageAfter hσ] at h
    exact Bool.false_ne_true h
  subst hv
  rw [vaultDeployStorage caller, Option.some.injEq] at hσ
  subst hσ
  rw [Ratsol.Ghost.mappingSum_eq_zero fun _ _ => rfl]
  rfl

#assert_proved vaultDeployEstablishes

/-- The deployment of `solc`'s output for Vault establishes the invariant of `Vault.spec`. -/
theorem vaultDeploymentEstablishes :
    Ratsol.Spec.DeploymentEstablishes interface [] vaultYul vaultCreationBytes vaultRuntimeBytes
      vaultSpec := by
  vc_deployment

#assert_proved vaultDeploymentEstablishes

end RatsolTest.Vault
