import RatsolTest.Owner.Code
import Ratsol

/-!
# Owner example: the constructor

The theorems run Owner's creation code (`ownerCreation`, read from the same `irOptimized` snapshot as
the runtime code) on `solc`'s creation bytecode, for any caller: the deployment
`Ratsol.Yul.deployStateWith` describes. The constructor takes no arguments.

- `ownerDeployCode`: without value, the creation code returns exactly `solc`'s runtime bytecode
  (`ownerRuntimeBytes`), the code the account holds afterwards.
- `ownerDeployStorage`: without value, the storage afterwards holds the caller in slot 0, with the
  upper 96 bits zero, and nothing else: the deployer is the owner.
- `ownerDeployValueReverts`: with any value, the deployment reverts (the constructor is not payable).

`datasize` and `dataoffset` read the numbers `ownerObjects` gives; that they are the ones
`Ratsol.Yul.solcObjects` takes from `solc`'s bytecode is checked by the kernel (`ownerObjects_read`).
-/

namespace RatsolTest.Owner

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- The data objects of Owner's creation code: `Owner_30` is the whole creation bytecode, and
    `Owner_30_deployed`, the runtime object, its last 201 bytes. -/
def ownerObjects : List DataObject :=
  [⟨.ofNat (0x4f776e65725f3330 * 2 ^ 192), .ofNat 0, .ofNat 242⟩,
   ⟨.ofNat (0x4f776e65725f33305f6465706c6f796564 * 2 ^ 120), .ofNat 41, .ofNat 201⟩]

theorem ownerObjects_read :
    solcObjects ownerYul ownerCreationBytes ownerRuntimeBytes = .ok ownerObjects := by kernel_rfl

theorem ownerCreationBytes_size : ownerCreationBytes.size = 242 := by kernel_rfl

theorem ownerRuntimeBytes_size : ownerRuntimeBytes.size = 201 := by kernel_rfl

/-- The runtime object is the end of the creation bytecode. -/
theorem ownerRuntimeBytes_extract : ownerCreationBytes.extract 41 242 = ownerRuntimeBytes := by
  kernel_rfl

/-- Owner deployed by `caller` with `value` wei. -/
def ownerDeploy (caller : AccountAddress) (value : UInt256) :
    Except Yul.Exception (Yul.State × List EvmYul.Literal) :=
  callDispatcher 100 .none (deployStateWith ownerCreation ownerCreationBytes ownerObjects caller value)

/-- The creation code returns exactly `solc`'s runtime bytecode. -/
theorem ownerDeployCode (caller : AccountAddress) :
    deployedCode (ownerDeploy caller ⟨0⟩) = some ownerRuntimeBytes := by
  simp only [deployedCode, ownerDeploy, deployStateWith, ownerObjects]
  rw [ownerCreation.eq_def]
  deploy_exec [ownerCreationBytes_size]
  have hc := ownerCreationBytes_size
  have h3 : ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
      ++ (UInt256.ofNat 128).toByteArray).size = 96 := size_three_words _ _ _
  -- `codecopy(128, 41, 201)`: the runtime object, then `return(128, 201)`
  rw [evmReturn_H_return, mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64,
    show (UInt256.ofNat 128).toNat = 128 from rfl, show (UInt256.ofNat 201).toNat = 201 from rfl,
    write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega), ownerRuntimeBytes_extract,
    readWithPadding_append_ge _ _ _ _ (by rw [ByteArray.size_append, size_zeroesNat]; omega),
    ByteArray.size_append, h3, size_zeroesNat, show 128 - (96 + (128 - 96)) = 0 by rfl,
    show 201 = ownerRuntimeBytes.size from ownerRuntimeBytes_size.symm]
  exact readWithPadding_self _ (by rw [ownerRuntimeBytes_size]; decide)

#assert_proved ownerDeployCode

/-- The storage after the deployment: the caller in slot 0, nothing else. -/
theorem ownerDeployStorage (caller : AccountAddress) (k : UInt256) :
    slotAfter k (ownerDeploy caller ⟨0⟩) = some (if k = .ofNat 0 then .ofNat caller.val else ⟨0⟩) := by
  simp only [slotAfter, storageAfter, ownerDeploy, deployStateWith, ownerObjects]
  rw [ownerCreation.eq_def]
  deploy_exec [ownerCreationBytes_size]
  have hw : (((RBTree.RBMap.find? (∅ : Storage) (UInt256.ofNat 0)).getD (UInt256.ofNat 0)).land
      (UInt256.ofNat 115792089237316195423570985007226406215939081747436879206741300988257197096960)).lor
        (UInt256.ofNat caller.val) = UInt256.ofNat caller.val := by
    show ((UInt256.ofNat 0).land _).lor _ = _
    rw [Ratsol.UInt256.land_ofNat, Ratsol.UInt256.lor_ofNat]
    simp only [Nat.zero_mod, Nat.zero_and, Nat.zero_or]
    rw [Nat.mod_eq_of_lt (by have := caller.isLt; unfold AccountAddress.size at this; omega)]
  rw [hw]
  by_cases hk : k = .ofNat 0
  · subst hk
    simp only [ite_true]
    exact Account.getD_find?_updateStorage _ _ _
  · rw [ite_eq_right hk, Account.find?_updateStorage_of_ne _ _ hk]
    rfl

#assert_proved ownerDeployStorage

/-- The constructor is not payable: any value reverts. -/
theorem ownerDeployValueReverts (caller : AccountAddress) (value : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (ownerDeploy caller value) = true := by
  simp only [ownerDeploy, deployStateWith]
  vc_prove

#assert_proved ownerDeployValueReverts

end RatsolTest.Owner
