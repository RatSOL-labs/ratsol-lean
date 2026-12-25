import RatsolTest.Tally.Code
import RatsolTest.Tally.Spec
import Ratsol

/-!
# Tally example: the constructor

The theorems run Tally's creation code (`tallyCreation`, read from the same `irOptimized` snapshot
as the runtime code) on `solc`'s creation bytecode followed by the constructor argument `cap`, for
any caller and any `cap`: the deployment `Ratsol.Yul.deployStateWith` describes.

- `tallyDeployCode`: without value, the creation code returns exactly `solc`'s runtime bytecode
  (`tallyRuntimeBytes`), the code the account holds afterwards.
- `tallyDeployStorage`: without value, the storage afterwards holds `cap` in slot 2 and nothing
  else: every count and the total start at 0.
- `tallyDeployValueReverts`: with any value, the deployment reverts (the constructor is not
  payable).
- `tallyDeployEstablishes`: the deployment establishes the invariant of `Tally.spec`, that the counts
  add up to the total: by `tallyDeployValueReverts` a deployment that does not revert has no value,
  and by `tallyDeployStorage` every count and the total then start at 0. Like the specification, it
  assumes `MappingSlotsInjective 3`: the sum reads every address's slot, and none of them may be
  `cap`'s.
- `tallyDeploymentEstablishes`: the same for the deployment read from `solc`'s output alone, proved by
  `vc_deployment` with none of the lemmas here.

`codesize()`, `datasize` and `dataoffset` read the numbers `tallyObjects` gives; that they are the
ones `Ratsol.Yul.solcObjects` takes from `solc`'s bytecode is checked by the kernel
(`tallyObjects_read`).
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- The data objects of Tally's creation code: `Tally_72` is the whole creation bytecode, and
    `Tally_72_deployed`, the runtime object, its last 363 bytes. -/
def tallyObjects : List DataObject :=
  [⟨.ofNat (0x54616c6c795f3732 * 2 ^ 192), .ofNat 0, .ofNat 466⟩,
   ⟨.ofNat (0x54616c6c795f37325f6465706c6f796564 * 2 ^ 120), .ofNat 103, .ofNat 363⟩]

theorem tallyObjects_read :
    solcObjects tallyYul tallyCreationBytes tallyRuntimeBytes = .ok tallyObjects := by kernel_rfl

theorem tallyCreationBytes_size : tallyCreationBytes.size = 466 := by kernel_rfl

theorem tallyRuntimeBytes_size : tallyRuntimeBytes.size = 363 := by kernel_rfl

/-- The runtime object is the end of the creation bytecode. -/
theorem tallyRuntimeBytes_extract : tallyCreationBytes.extract 103 466 = tallyRuntimeBytes := by
  kernel_rfl

/-- Tally deployed by `caller` with `value` wei and the constructor argument `cap`. -/
def tallyDeploy (caller : AccountAddress) (value cap : UInt256) :
    Except Yul.Exception (Yul.State × List EvmYul.Literal) :=
  callDispatcher 100 .none
    (deployStateWith tallyCreation (tallyCreationBytes ++ cap.toByteArray) tallyObjects caller value)

/-- Memory after the free memory pointer is set to 160: three words. -/
private theorem three_words_size :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
      ++ (UInt256.ofNat 160).toByteArray).size = 96 :=
  size_three_words _ _ _

private theorem args_size (cap : UInt256) : (tallyCreationBytes ++ cap.toByteArray).size = 498 := by
  rw [ByteArray.size_append, tallyCreationBytes_size, size_toByteArray]

/-- Memory after the argument is copied to 128: three words, a zero word, then `cap`. -/
private theorem memory_size (cap : UInt256) :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 160).toByteArray
      ++ ffi.ByteArray.zeroesNat (128 - ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
        ++ (UInt256.ofNat 160).toByteArray).size) ++ cap.toByteArray).size = 160 := by
  rw [ByteArray.size_append, ByteArray.size_append, three_words_size, size_zeroesNat, size_toByteArray]

private theorem prefix_size :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 160).toByteArray
      ++ ffi.ByteArray.zeroesNat (128 - ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
        ++ (UInt256.ofNat 160).toByteArray).size)).size = 128 := by
  rw [ByteArray.size_append, three_words_size, size_zeroesNat]

/-- The creation code returns exactly `solc`'s runtime bytecode. -/
theorem tallyDeployCode (caller : AccountAddress) (cap : UInt256) :
    deployedCode (tallyDeploy caller ⟨0⟩ cap) = some tallyRuntimeBytes := by
  simp only [deployedCode, tallyDeploy, deployStateWith, tallyObjects]
  rw [tallyCreation.eq_def]
  deploy_exec [tallyCreationBytes_size]
  simp only [mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64]
  -- `codecopy(128, 466, 32)`: the argument
  have hargs := args_size cap
  have hc := tallyCreationBytes_size
  have h3 := three_words_size
  have hm := memory_size cap
  have hp := prefix_size
  rw [write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega),
    show (466 : Nat) + 32 = tallyCreationBytes.size + cap.toByteArray.size by
      rw [tallyCreationBytes_size, size_toByteArray],
    show (466 : Nat) = tallyCreationBytes.size from tallyCreationBytes_size.symm,
    extract_append_right]
  simp only [mload_memory, mload_activeWords, evmReturn_H_return]
  -- `mload(64)`: the free memory pointer, 160
  rw [mload_fst_eq _ _
      (by simp only [mload_memory, show (UInt256.ofNat 64).toNat = 64 from rfl]; omega)
      (by simp only [mload_activeWords]; decide)]
  simp only [mload_memory]
  rw [show (UInt256.ofNat 64).toNat = 64 from rfl,
    readWithPadding_append_le _ _ _ _ (by decide) (by omega),
    readWithPadding_append_le _ _ _ _ (by decide) (by omega),
    readWithPadding_append _ _ _ (by simp [ByteArray.size_append, size_toByteArray])
      (size_toByteArray _), fromByteArrayBigEndian_toByteArray]
  -- `codecopy(160, 103, 363)`: the runtime object, then `return(160, 363)`
  rw [show (UInt256.ofNat 160).toNat = 160 from rfl, show (UInt256.ofNat 363).toNat = 363 from rfl,
    write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega),
    extract_append_le _ _ _ _ (by omega), tallyRuntimeBytes_extract,
    readWithPadding_append_ge _ _ _ _ (by rw [ByteArray.size_append, size_zeroesNat]; omega),
    ByteArray.size_append, memory_size, size_zeroesNat,
    show 160 - (160 + (160 - 160)) = 0 by rfl, show 363 = tallyRuntimeBytes.size from tallyRuntimeBytes_size.symm]
  exact readWithPadding_self _ (by rw [tallyRuntimeBytes_size]; decide)

#assert_proved tallyDeployCode

/-- The storage after the deployment: `cap` in slot 2, nothing else. -/
theorem tallyDeployStorage (caller : AccountAddress) (cap k : UInt256) :
    slotAfter k (tallyDeploy caller ⟨0⟩ cap) = some (if k = .ofNat 2 then cap else ⟨0⟩) := by
  simp only [slotAfter, storageAfter, tallyDeploy, deployStateWith, tallyObjects]
  rw [tallyCreation.eq_def]
  deploy_exec [tallyCreationBytes_size]
  simp only [mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64]
  have hargs := args_size cap
  have h3 := three_words_size
  have hm := memory_size cap
  have hp := prefix_size
  rw [write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega),
    show (466 : Nat) + 32 = tallyCreationBytes.size + cap.toByteArray.size by
      rw [tallyCreationBytes_size, size_toByteArray],
    show (466 : Nat) = tallyCreationBytes.size from tallyCreationBytes_size.symm,
    extract_append_right]
  have hm := memory_size cap
  have hp := prefix_size
  -- `mload(128)`: the argument
  rw [mload_fst_eq _ _ (by dsimp only; rw [show (UInt256.ofNat 128).toNat = 128 from rfl]; omega)
      (by dsimp only; decide),
    show (UInt256.ofNat 128).toNat = 128 from rfl,
    readWithPadding_append _ _ _ prefix_size (size_toByteArray _), fromByteArrayBigEndian_toByteArray]
  by_cases hk : k = .ofNat 2
  · subst hk
    simp only [ite_true]
    exact Account.getD_find?_updateStorage _ _ _
  · rw [ite_eq_right hk, Account.find?_updateStorage_of_ne _ _ hk]
    rfl

#assert_proved tallyDeployStorage

/-- The constructor is not payable: any value reverts. -/
theorem tallyDeployValueReverts (caller : AccountAddress) (value cap : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (tallyDeploy caller value cap) = true := by
  simp only [tallyDeploy, deployStateWith]
  vc_prove

#assert_proved tallyDeployValueReverts

open Ratsol.Layout Ratsol.Spec Ratsol.Ghost in
/-- The deployment establishes the invariant of `Tally.spec`: the counts add up to the total. -/
theorem tallyDeployEstablishes :
    Establishes interface [.uint 256]
      (fun caller value args => tallyDeploy caller value (.ofNat (args.getD 0 0))) tallySpec := by
  establishes_goal
  intro hinj caller value x hx σ hσ
  -- a deployment with a value reverts, so it leaves no storage
  have hv : value = ⟨0⟩ := by
    by_contra hv
    have h := tallyDeployValueReverts caller value (.ofNat x) hv
    rw [callReverted_of_storageAfter hσ] at h
    exact Bool.false_ne_true h
  subst hv
  have hw (k : UInt256) : slotWord σ k = if k = .ofNat 2 then (UInt256.ofNat x).toNat else 0 := by
    rw [slotWord_of_slotAfter hσ (tallyDeployStorage caller _ k)]
    split <;> rfl
  -- no count is in slot 2, so every count is 0
  have hsum : mappingSum (slotWord σ) 0 = 0 := mappingSum_eq_zero fun a ha => by
    rw [entry, hw, ite_eq_right]
    intro h
    have := hinj.2 (.ofNat 0) (.ofNat a) (by decide) (by rw [toNat_ofNat_lt (by omega)]; exact ha)
    rw [h] at this
    exact absurd this (by decide)
  rw [hsum, hw, ite_eq_right (by decide)]

#assert_proved tallyDeployEstablishes

/-- The deployment of `solc`'s output for Tally establishes the invariant of `Tally.spec`. -/
theorem tallyDeploymentEstablishes :
    Ratsol.Spec.DeploymentEstablishes interface [.uint 256] tallyYul tallyCreationBytes
      tallyRuntimeBytes tallySpec := by
  vc_deployment

#assert_proved tallyDeploymentEstablishes

end RatsolTest.Tally
