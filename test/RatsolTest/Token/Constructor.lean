import RatsolTest.Token.Code
import RatsolTest.Token.Spec
import Ratsol

/-!
# Token example: the constructor

The theorems run Token's creation code (`tokenCreation`, read from the same `irOptimized` snapshot
as the runtime code) on `solc`'s creation bytecode followed by the constructor argument `supply`,
for any caller and any `supply`: the deployment `Ratsol.Yul.deployStateWith` describes.

- `tokenDeployCode`: without value, the creation code returns exactly `solc`'s runtime bytecode
  (`tokenRuntimeBytes`), the code the account holds afterwards.
- `tokenDeployStorage`: without value, the storage afterwards holds `supply` in slot 1
  (`totalSupply`) and in the slot of `balanceOf[caller]` (`mappingSlot 0 caller`, the `balSlot
  caller` of the other Token theorems), and nothing else: the deployer holds the whole supply. The
  theorem assumes nothing about keccak256: if the two slots were the same, both writes would still
  leave `supply` there.
- `tokenDeployValueReverts`: with any value, the deployment reverts (the constructor is not
  payable).
- `tokenDeployEstablishes`: the deployment establishes the invariant of `Token.spec`, that the
  balances add up to `totalSupply`: by `tokenDeployValueReverts` a deployment that ends normally had
  no value, and by `tokenDeployStorage` the deployer's balance is then the only one that is not 0,
  under the specification's collision freedom hypothesis.
- `tokenDeploymentEstablishes`: the same for the deployment read from `solc`'s output alone, proved by
  `vc_deployment`, with none of the theorems above.

`codesize()`, `datasize` and `dataoffset` read the numbers `tokenObjects` gives; that they are the
ones `Ratsol.Yul.solcObjects` takes from `solc`'s bytecode is checked by the kernel
(`tokenObjects_read`).
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul Ratsol.Layout

/-- The data objects of Token's creation code: `Token_61` is the whole creation bytecode, and
    `Token_61_deployed`, the runtime object, its last 415 bytes. -/
def tokenObjects : List DataObject :=
  [⟨.ofNat (0x546f6b656e5f3631 * 2 ^ 192), .ofNat 0, .ofNat 531⟩,
   ⟨.ofNat (0x546f6b656e5f36315f6465706c6f796564 * 2 ^ 120), .ofNat 116, .ofNat 415⟩]

theorem tokenObjects_read :
    solcObjects tokenYul tokenCreationBytes tokenRuntimeBytes = .ok tokenObjects := by kernel_rfl

theorem tokenCreationBytes_size : tokenCreationBytes.size = 531 := by kernel_rfl

theorem tokenRuntimeBytes_size : tokenRuntimeBytes.size = 415 := by kernel_rfl

/-- The runtime object is the end of the creation bytecode. -/
theorem tokenRuntimeBytes_extract : tokenCreationBytes.extract 116 531 = tokenRuntimeBytes := by
  kernel_rfl

/-- Token deployed by `caller` with `value` wei and the constructor argument `supply`. -/
def tokenDeploy (caller : AccountAddress) (value supply : UInt256) :
    Except Yul.Exception (Yul.State × List EvmYul.Literal) :=
  callDispatcher 100 .none
    (deployStateWith tokenCreation (tokenCreationBytes ++ supply.toByteArray) tokenObjects caller value)

/-- Memory after the free memory pointer is set to 160: three words. -/
private theorem three_words_size :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
      ++ (UInt256.ofNat 160).toByteArray).size = 96 :=
  size_three_words _ _ _

private theorem args_size (supply : UInt256) : (tokenCreationBytes ++ supply.toByteArray).size = 563 := by
  rw [ByteArray.size_append, tokenCreationBytes_size, size_toByteArray]

/-- Memory after the argument is copied to 128: three words, a zero word, then `supply`. -/
private theorem memory_size (supply : UInt256) :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 160).toByteArray
      ++ ffi.ByteArray.zeroesNat (128 - ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
        ++ (UInt256.ofNat 160).toByteArray).size) ++ supply.toByteArray).size = 160 := by
  rw [ByteArray.size_append, ByteArray.size_append, three_words_size, size_zeroesNat, size_toByteArray]

private theorem prefix_size :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 160).toByteArray
      ++ ffi.ByteArray.zeroesNat (128 - ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
        ++ (UInt256.ofNat 160).toByteArray).size)).size = 128 := by
  rw [ByteArray.size_append, three_words_size, size_zeroesNat]

/-- The creation code returns exactly `solc`'s runtime bytecode. -/
theorem tokenDeployCode (caller : AccountAddress) (supply : UInt256) :
    deployedCode (tokenDeploy caller ⟨0⟩ supply) = some tokenRuntimeBytes := by
  simp only [deployedCode, tokenDeploy, deployStateWith, tokenObjects]
  rw [tokenCreation.eq_def]
  deploy_exec [tokenCreationBytes_size]
  have hargs := args_size supply
  have hc := tokenCreationBytes_size
  have h3 := three_words_size
  simp only [evmReturn_H_return]
  -- `mload(64)`, after the mapping slot is hashed: the free memory pointer, 160
  rw [mload_fst_eq _ (.ofNat 64)]
  case hw =>
    simp only [keccak256_activeWords, mstore_activeWords, mload_activeWords]
    decide
  all_goals
    simp only [mstore_memory_eq, mload_memory, keccak256_memory, show (UInt256.ofNat 64).toNat = 64 from rfl,
      write_empty_64]
    rw [write_slice_past_end (tokenCreationBytes ++ supply.toByteArray) _ 531 32 128 (by decide) (by omega)
        (by omega),
      show (531 : Nat) + 32 = tokenCreationBytes.size + supply.toByteArray.size by
        rw [tokenCreationBytes_size, size_toByteArray],
      show (531 : Nat) = tokenCreationBytes.size from tokenCreationBytes_size.symm,
      extract_append_right]
    simp only [ByteArray.append_assoc, show (UInt256.ofNat 0).toNat = 0 from rfl,
      show (UInt256.ofNat 32).toNat = 32 from rfl]
    rw [write_word_head _ _ _ (size_toByteArray _) (size_toByteArray _),
      write_word_second _ _ _ _ (size_toByteArray _) (size_toByteArray _) (size_toByteArray _)]
  case hs =>
    simp only [ByteArray.size_append, size_toByteArray, size_zeroesNat]
    decide
  rw [readWithPadding_append_ge _ _ _ _ (by simp only [size_toByteArray]; decide),
    readWithPadding_append_ge _ _ _ _ (by simp only [size_toByteArray]; decide)]
  simp only [size_toByteArray, show 64 - 32 - 32 = 0 from rfl]
  rw [readWithPadding_prefix _ _ 32 (size_toByteArray _) (by decide), fromByteArrayBigEndian_toByteArray]
  -- `codecopy(160, 116, 415)`: the runtime object, then `return(160, 415)`
  rw [show (UInt256.ofNat 160).toNat = 160 from rfl, show (UInt256.ofNat 415).toNat = 415 from rfl,
    write_slice_past_end _ _ _ _ _ (by decide) (by omega)
      (by simp only [ByteArray.size_append, size_toByteArray, size_zeroesNat]; omega),
    extract_append_le _ _ _ _ (by omega), tokenRuntimeBytes_extract,
    readWithPadding_append_ge _ _ _ _
      (by simp only [ByteArray.size_append, size_toByteArray, size_zeroesNat]; omega)]
  simp only [ByteArray.size_append, size_toByteArray, size_zeroesNat]
  rw [show 415 = tokenRuntimeBytes.size from tokenRuntimeBytes_size.symm]
  exact readWithPadding_self _ (by rw [tokenRuntimeBytes_size]; decide)

#assert_proved tokenDeployCode

/-- The storage after the deployment: `supply` in `totalSupply` and in the caller's balance,
    nothing else. -/
theorem tokenDeployStorage (caller : AccountAddress) (supply k : UInt256) :
    slotAfter k (tokenDeploy caller ⟨0⟩ supply)
      = some (if k = .ofNat 1 ∨ k = mappingSlot (.ofNat 0) (.ofNat caller.val) then supply else ⟨0⟩) := by
  simp only [slotAfter, storageAfter, tokenDeploy, deployStateWith, tokenObjects]
  rw [tokenCreation.eq_def]
  deploy_exec [tokenCreationBytes_size]
  have hargs := args_size supply
  have hc := tokenCreationBytes_size
  have h3 := three_words_size
  have hm := memory_size supply
  have hp := prefix_size
  simp only [mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64]
  rw [write_slice_past_end (tokenCreationBytes ++ supply.toByteArray) _ 531 32 128 (by decide) (by omega)
      (by omega),
    show (531 : Nat) + 32 = tokenCreationBytes.size + supply.toByteArray.size by
      rw [tokenCreationBytes_size, size_toByteArray],
    show (531 : Nat) = tokenCreationBytes.size from tokenCreationBytes_size.symm,
    extract_append_right]
  -- `mload(128)`: the argument
  rw [mload_fst_eq _ _ (by dsimp only; rw [show (UInt256.ofNat 128).toNat = 128 from rfl]; omega)
      (by dsimp only; decide),
    show (UInt256.ofNat 128).toNat = 128 from rfl,
    readWithPadding_append _ _ _ prefix_size (size_toByteArray _), fromByteArrayBigEndian_toByteArray]
  -- `mstore(0, caller())`, `mstore(32, 0)`, `keccak256(0, 64)`: the slot of `balanceOf[caller]`
  simp only [keccak256_fst, ByteArray.append_assoc]
  simp only [mstore_memory_eq, mload_memory, show (UInt256.ofNat 0).toNat = 0 from rfl,
    show (UInt256.ofNat 32).toNat = 32 from rfl, show (UInt256.ofNat 64).toNat = 64 from rfl]
  rw [write_word_head _ _ _ (size_toByteArray _) (size_toByteArray _),
    write_word_second _ _ _ _ (size_toByteArray _) (size_toByteArray _) (size_toByteArray _),
    ← ByteArray.append_assoc,
    readWithPadding_prefix _ _ 64 (by rw [ByteArray.size_append, size_toByteArray, size_toByteArray])
      (by decide),
    mappingSlot_fold]
  by_cases hb : k = mappingSlot (.ofNat 0) (.ofNat caller.val)
  · subst hb
    simp only [or_true, ite_true]
    exact Account.getD_find?_updateStorage _ _ _
  · rw [Account.find?_updateStorage_of_ne _ _ hb]
    by_cases h1 : k = .ofNat 1
    · subst h1
      simp only [true_or, ite_true]
      exact Account.getD_find?_updateStorage _ _ _
    · rw [ite_eq_right (by simp only [h1, hb, or_self, not_false_eq_true]),
        Account.find?_updateStorage_of_ne _ _ h1]
      rfl

#assert_proved tokenDeployStorage

/-- The constructor is not payable: any value reverts. -/
theorem tokenDeployValueReverts (caller : AccountAddress) (value supply : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (tokenDeploy caller value supply) = true := by
  simp only [tokenDeploy, deployStateWith]
  vc_prove

#assert_proved tokenDeployValueReverts

/-- The deployment, with the constructor argument as the word it is encoded as, establishes the
    invariant of `Token.spec`. -/
theorem tokenDeployEstablishes :
    Ratsol.Spec.Establishes interface [.uint 256]
      (fun caller value args => tokenDeploy caller value (.ofNat (args.getD 0 0))) tokenSpec := by
  establishes_goal
  intro hinj caller value supply _ σ hσ
  have hv : value = ⟨0⟩ := by
    by_contra hv
    have h := tokenDeployValueReverts caller value (.ofNat supply) hv
    rw [Ratsol.Spec.callReverted_of_storageAfter hσ] at h
    exact Bool.false_ne_true h
  subst hv
  exact balancesAddUp_of_single hinj (addr_lt caller) fun k => by
    rw [Ratsol.Spec.slotWord_of_slotAfter hσ (tokenDeployStorage caller _ k)]
    split <;> rfl

#assert_proved tokenDeployEstablishes

/-- The deployment of `solc`'s output for Token establishes the invariant of `Token.spec`. -/
theorem tokenDeploymentEstablishes :
    Ratsol.Spec.DeploymentEstablishes interface [.uint 256] tokenYul tokenCreationBytes
      tokenRuntimeBytes tokenSpec := by
  vc_deployment

#assert_proved tokenDeploymentEstablishes

end RatsolTest.Token
