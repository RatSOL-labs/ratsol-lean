import RatsolTest.Range.Code
import RatsolTest.Range.Spec
import Ratsol

/-!
# Range example: the constructor

The theorems run Range's creation code (`rangeCreation`, read from the same `irOptimized` snapshot
as the runtime code) on `solc`'s creation bytecode followed by the constructor argument `start`, for
any caller and any `start`: the deployment `Ratsol.Yul.deployStateWith` describes.

- `rangeDeployCode`: without value and with a `start` below `2 ^ 128`, the creation code returns
  exactly `solc`'s runtime bytecode (`rangeRuntimeBytes`), the code the account holds afterwards.
- `rangeDeployStorage`: under the same conditions, the storage afterwards holds `start` in both
  halves of slot 0 and the caller in slot 1, and nothing else.
- `rangeDeployValueReverts`: with any value, the deployment reverts (the constructor is not
  payable).
- `rangeDeployStartReverts`: with a `start` of `2 ^ 128` or more, the deployment reverts: the
  argument is not a `uint128`, and the ABI decoder rejects it.
- `rangeDeployEstablishes`: the deployment establishes the invariant of `Range.spec`, that the range
  is not empty: by `rangeDeployValueReverts` a deployment that ends normally had no value, and by
  `rangeDeployStorage` it leaves `low` and `high` both at `start`.
- `rangeDeploymentEstablishes`: the same for the deployment read from `solc`'s output alone, proved by
  `vc_deployment`, with none of the theorems above.

`codesize()`, `datasize` and `dataoffset` read the numbers `rangeObjects` gives; that they are the
ones `Ratsol.Yul.solcObjects` takes from `solc`'s bytecode is checked by the kernel
(`rangeObjects_read`).
-/

namespace RatsolTest.Range

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.Yul

/-- The data objects of Range's creation code: `Range_84` is the whole creation bytecode, and
    `Range_84_deployed`, the runtime object, its last 653 bytes. -/
def rangeObjects : List DataObject :=
  [⟨.ofNat (0x52616e67655f3834 * 2 ^ 192), .ofNat 0, .ofNat 804⟩,
   ⟨.ofNat (0x52616e67655f38345f6465706c6f796564 * 2 ^ 120), .ofNat 151, .ofNat 653⟩]

theorem rangeCreationBytes_size : rangeCreationBytes.size = 804 := by kernel_rfl

theorem rangeRuntimeBytes_size : rangeRuntimeBytes.size = 653 := by kernel_rfl

/-- The runtime object is the end of the creation bytecode. -/
theorem rangeRuntimeBytes_extract : rangeCreationBytes.extract 151 804 = rangeRuntimeBytes := by
  kernel_rfl

/-- The names of the creation object and of the runtime object in Range's `irOptimized` output. -/
private theorem rangeObject_names :
    (do let o ← readObject rangeYul; return (o.name, (← o.deployed).name))
      = Except.ok (ε := String) ("Range_84", "Range_84_deployed") := by kernel_rfl

/-- `creationObjects` on Range's bytecode, from the sizes and `rangeRuntimeBytes_extract`. -/
private theorem rangeCreationObjects :
    creationObjects "Range_84" "Range_84_deployed" rangeCreationBytes rangeRuntimeBytes
      = .ok rangeObjects := by
  have hc : nameWord "Range_84" = .ok (.ofNat (0x52616e67655f3834 * 2 ^ 192)) := by kernel_rfl
  have hr : nameWord "Range_84_deployed"
      = .ok (.ofNat (0x52616e67655f38345f6465706c6f796564 * 2 ^ 120)) := by kernel_rfl
  unfold creationObjects
  simp only [rangeCreationBytes_size, rangeRuntimeBytes_size, show 804 - 653 = 151 from rfl,
    rangeRuntimeBytes_extract, beq_self_eq_true, hc, hr]
  rfl

/-- Checked in two parts: one `kernel_rfl` over all of `solcObjects` compares the 653 bytes of
    the runtime object inside `creationObjects` and needs more than 10 GB, where
    `rangeRuntimeBytes_extract` does not. -/
theorem rangeObjects_read :
    solcObjects rangeYul rangeCreationBytes rangeRuntimeBytes = .ok rangeObjects := by
  have h := rangeObject_names
  unfold solcObjects
  cases hr : readObject rangeYul with
  | error e => rw [hr] at h; cases h
  | ok o =>
    rw [hr] at h
    cases hd : o.deployed with
    | error e => simp [hd, bind, Except.bind] at h
    | ok d =>
      simp only [hd, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      simp only [bind, Except.bind, hd, h.1, h.2]
      exact rangeCreationObjects

/-- Range deployed by `caller` with `value` wei and the constructor argument `start`, one word. -/
def rangeDeploy (caller : AccountAddress) (value start : UInt256) :
    Except Yul.Exception (Yul.State × List EvmYul.Literal) :=
  callDispatcher 100 .none
    (deployStateWith rangeCreation (rangeCreationBytes ++ start.toByteArray) rangeObjects caller value)

/-- Memory after the free memory pointer is set to 160: three words. -/
private theorem three_words_size :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
      ++ (UInt256.ofNat 160).toByteArray).size = 96 :=
  size_three_words _ _ _

private theorem args_size (start : UInt256) :
    (rangeCreationBytes ++ start.toByteArray).size = 836 := by
  rw [ByteArray.size_append, rangeCreationBytes_size, size_toByteArray]

/-- Memory after the argument is copied to 128: three words, a zero word, then `start`. -/
private theorem memory_size (start : UInt256) :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 160).toByteArray
      ++ ffi.ByteArray.zeroesNat (128 - ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
        ++ (UInt256.ofNat 160).toByteArray).size) ++ start.toByteArray).size = 160 := by
  rw [ByteArray.size_append, ByteArray.size_append, three_words_size, size_zeroesNat, size_toByteArray]

private theorem prefix_size :
    ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 160).toByteArray
      ++ ffi.ByteArray.zeroesNat (128 - ((UInt256.ofNat 0).toByteArray ++ (UInt256.ofNat 0).toByteArray
        ++ (UInt256.ofNat 160).toByteArray).size)).size = 128 := by
  rw [ByteArray.size_append, three_words_size, size_zeroesNat]

/-- The machine state before the creation code runs. -/
local notation "ms₀" => MachineState.mk (UInt256.ofNat 0) (UInt256.ofNat 0) (ByteArray.mk #[])
  (ByteArray.mk #[]) (ByteArray.mk #[])

/-- The machine state after `mstore(64, 160)`. -/
local notation "ms₁" => MachineState.mstore ms₀ (UInt256.ofNat 64) (UInt256.ofNat 160)

/-- `mload(128)` after `codecopy(128, 804, 32)`: the argument. Unlike Tally's `cap`, `start` decides
    a branch (the `uint128` check), so `deploy_exec` needs this value while it runs. -/
private theorem mload_start (start : UInt256) :
    (MachineState.mload (MachineState.mk (ms₁).gasAvailable
      (UInt256.ofNat (MachineState.M (ms₁).activeWords.toNat 128 32))
      ((rangeCreationBytes ++ start.toByteArray).write 804 (ms₁).memory 128 32)
      (ms₁).returnData (ms₁).H_return) (UInt256.ofNat 128)).1 = start := by
  have hargs := args_size start
  have hc := rangeCreationBytes_size
  have h3 := three_words_size
  have hp := prefix_size
  have hm := memory_size start
  simp only [mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64]
  rw [write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega),
    show (804 : Nat) + 32 = rangeCreationBytes.size + start.toByteArray.size by
      rw [rangeCreationBytes_size, size_toByteArray],
    show (804 : Nat) = rangeCreationBytes.size from rangeCreationBytes_size.symm,
    extract_append_right]
  rw [mload_fst_eq _ _ (by dsimp only; rw [show (UInt256.ofNat 128).toNat = 128 from rfl]; omega)
      (by dsimp only; decide),
    show (UInt256.ofNat 128).toNat = 128 from rfl,
    readWithPadding_append _ _ _ prefix_size (size_toByteArray _), fromByteArrayBigEndian_toByteArray]

/-- The `uint128` check `and(value, sub(shl(128, 1), 1))` keeps an argument below `2 ^ 128`. -/
private theorem land_uint128_mask (start : UInt256) (hs : start.toNat < 2 ^ 128) :
    start.land (UInt256.ofNat 340282366920938463463374607431768211455) = start := by
  obtain ⟨v, hv, rfl⟩ := Ratsol.UInt256.exists_ofNat start
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hv] at hs
  rw [Ratsol.UInt256.land_ofNat, Nat.mod_eq_of_lt hv,
    show 340282366920938463463374607431768211455 % 2 ^ 256 = 2 ^ 128 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs]

private theorem eq_refl_word (a : UInt256) : a.eq a = UInt256.ofNat 1 := by
  simp [UInt256.eq, UInt256.fromBool, Bool.toUInt256]

/-- The creation code returns exactly `solc`'s runtime bytecode. -/
theorem rangeDeployCode (caller : AccountAddress) (start : UInt256) (hs : start.toNat < 2 ^ 128) :
    deployedCode (rangeDeploy caller ⟨0⟩ start) = some rangeRuntimeBytes := by
  simp only [deployedCode, rangeDeploy, deployStateWith, rangeObjects]
  rw [rangeCreation.eq_def]
  deploy_exec [rangeCreationBytes_size, mload_start, land_uint128_mask start hs, eq_refl_word]
  simp only [mstore_memory_eq, show (UInt256.ofNat 64).toNat = 64 from rfl, write_empty_64]
  -- `codecopy(128, 804, 32)`: the argument
  have hargs := args_size start
  have hc := rangeCreationBytes_size
  have h3 := three_words_size
  have hm := memory_size start
  have hp := prefix_size
  rw [write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega),
    show (804 : Nat) + 32 = rangeCreationBytes.size + start.toByteArray.size by
      rw [rangeCreationBytes_size, size_toByteArray],
    show (804 : Nat) = rangeCreationBytes.size from rangeCreationBytes_size.symm,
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
  -- `codecopy(160, 151, 653)`: the runtime object, then `return(160, 653)`
  rw [show (UInt256.ofNat 160).toNat = 160 from rfl, show (UInt256.ofNat 653).toNat = 653 from rfl,
    write_slice_past_end _ _ _ _ _ (by decide) (by omega) (by omega),
    extract_append_le _ _ _ _ (by omega), rangeRuntimeBytes_extract,
    readWithPadding_append_ge _ _ _ _ (by rw [ByteArray.size_append, size_zeroesNat]; omega),
    ByteArray.size_append, memory_size, size_zeroesNat,
    show 160 - (160 + (160 - 160)) = 0 by rfl,
    show 653 = rangeRuntimeBytes.size from rangeRuntimeBytes_size.symm]
  exact readWithPadding_self _ (by rw [rangeRuntimeBytes_size]; decide)

#assert_proved rangeDeployCode

/-- The word the constructor writes to slot 0: `start` as `low` (bits 0 to 127) and as `high`
    (bits 128 to 255). -/
private theorem pack_start (start : UInt256) (hs : start.toNat < 2 ^ 128) :
    start.lor ((start.shiftLeft (UInt256.ofNat 128)).land (UInt256.ofNat
      115792089237316195423570985008687907852929702298719625575994209400481361428480))
      = UInt256.ofNat (start.toNat * 2 ^ 128 + start.toNat) := by
  obtain ⟨v, hv, rfl⟩ := Ratsol.UInt256.exists_ofNat start
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hv] at hs ⊢
  have hb : v * 2 ^ 128 < 2 ^ 256 := by
    have := Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos 128); simpa [← Nat.pow_add] using this
  rw [Ratsol.UInt256.shiftLeft_ofNat, ite_eq_right (by decide), Ratsol.UInt256.land_ofNat,
    Ratsol.UInt256.lor_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftLeft_eq,
    show (128 : Nat) % 2 ^ 256 = 128 from rfl, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb,
    show 115792089237316195423570985008687907852929702298719625575994209400481361428480 % 2 ^ 256
      = (2 ^ 128 - 1) * 2 ^ 128 from rfl, Ratsol.VC.and_run, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hb, Nat.or_comm,
    Ratsol.VC.or_sep _ _ 128 (Nat.mul_mod_left _ _) hs]

/-- The storage after the deployment: `start` in both halves of slot 0 (`low` and `high`), the
    caller in slot 1 (`keeper`, with `frozen` clear), nothing else. -/
theorem rangeDeployStorage (caller : AccountAddress) (start k : UInt256) (hs : start.toNat < 2 ^ 128) :
    slotAfter k (rangeDeploy caller ⟨0⟩ start)
      = some (if k = .ofNat 0 then .ofNat (start.toNat * 2 ^ 128 + start.toNat)
        else if k = .ofNat 1 then .ofNat caller.val else ⟨0⟩) := by
  simp only [slotAfter, storageAfter, rangeDeploy, deployStateWith, rangeObjects]
  rw [rangeCreation.eq_def]
  deploy_exec [rangeCreationBytes_size, mload_start, land_uint128_mask start hs, eq_refl_word]
  -- `sstore(1, or(and(sload(1), not(sub(shl(160, 1), 1))), caller()))` on an empty slot 1
  have hcaller : ∀ o : Option UInt256, o = none →
      ((o.getD (UInt256.ofNat 0)).land (UInt256.ofNat
        115792089237316195423570985007226406215939081747436879206741300988257197096960)).lor
        (UInt256.ofNat caller.val) = UInt256.ofNat caller.val := by
    rintro o rfl
    simp only [Option.getD_none, Ratsol.UInt256.land_ofNat, Ratsol.UInt256.lor_ofNat, Nat.zero_mod,
      Nat.zero_and, Nat.zero_or, Ratsol.UInt256.ofNat_mod]
  rw [pack_start start hs,
    Account.find?_updateStorage_of_ne _ _ (show UInt256.ofNat 1 ≠ UInt256.ofNat 0 by decide),
    hcaller _ (by rfl), show (340282366920938463463374607431768211456 : Nat) = 2 ^ 128 from rfl]
  by_cases h1 : k = .ofNat 1
  · subst h1
    rw [ite_eq_right (by decide), ite_eq_left rfl]
    exact Account.getD_find?_updateStorage _ _ _
  · rw [Account.find?_updateStorage_of_ne _ _ h1]
    by_cases h0 : k = .ofNat 0
    · subst h0
      rw [ite_eq_left rfl]
      exact Account.getD_find?_updateStorage _ _ _
    · rw [ite_eq_right h0, ite_eq_right h1, Account.find?_updateStorage_of_ne _ _ h0]
      rfl

#assert_proved rangeDeployStorage

/-- The constructor is not payable: any value reverts. -/
theorem rangeDeployValueReverts (caller : AccountAddress) (value start : UInt256)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (rangeDeploy caller value start) = true := by
  simp only [rangeDeploy, deployStateWith]
  vc_prove

#assert_proved rangeDeployValueReverts

/-- The `uint128` check fails for an argument of `2 ^ 128` or more. -/
private theorem eq_land_uint128_mask_of_ge (start : UInt256) (hs : 2 ^ 128 ≤ start.toNat) :
    start.eq (start.land (UInt256.ofNat 340282366920938463463374607431768211455)) = UInt256.ofNat 0 := by
  obtain ⟨v, hv, rfl⟩ := Ratsol.UInt256.exists_ofNat start
  rw [Ratsol.UInt256.toNat_ofNat, Nat.mod_eq_of_lt hv] at hs
  rw [Ratsol.UInt256.land_ofNat, Nat.mod_eq_of_lt hv,
    show 340282366920938463463374607431768211455 % 2 ^ 256 = 2 ^ 128 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Ratsol.UInt256.eq_ofNat, Nat.mod_eq_of_lt hv,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 128)) (by decide : 2 ^ 128 < 2 ^ 256))]
  exact ite_eq_right (by have := Nat.mod_lt v (Nat.two_pow_pos 128); omega)

/-- An argument that is not a `uint128` reverts, with or without value. -/
theorem rangeDeployStartReverts (caller : AccountAddress) (value start : UInt256)
    (hs : 2 ^ 128 ≤ start.toNat) :
    callReverted (rangeDeploy caller value start) = true := by
  by_cases hv : value = UInt256.ofNat 0
  · subst hv
    simp only [callReverted, rangeDeploy, deployStateWith, rangeObjects]
    rw [rangeCreation.eq_def]
    deploy_exec [rangeCreationBytes_size, mload_start, eq_land_uint128_mask_of_ge start hs]
  · exact rangeDeployValueReverts caller value start hv

#assert_proved rangeDeployStartReverts

/-- The deployment establishes the invariant of `Range.spec`. -/
theorem rangeDeployEstablishes :
    Ratsol.Spec.Establishes interface [.uint 128]
      (fun caller value args => rangeDeploy caller value (.ofNat (args.getD 0 0))) rangeSpec := by
  establishes_goal
  intro caller value x hx σ hσ
  -- a deployment with a value reverts, so it leaves no storage
  have hv : value = ⟨0⟩ := by
    by_contra hv
    have h := rangeDeployValueReverts caller value (.ofNat x) hv
    rw [Ratsol.Spec.callReverted_of_storageAfter hσ] at h
    exact Bool.false_ne_true h
  subst hv
  have hx' : (UInt256.ofNat x).toNat = x := Ratsol.Spec.toNat_ofNat_lt (by omega)
  -- slot 0 holds `start` as both `low` and `high`
  have h0 := rangeDeployStorage caller (.ofNat x) (.ofNat 0) (by rw [hx']; exact hx)
  rw [ite_eq_left rfl, hx'] at h0
  rw [Ratsol.Spec.slotWord_of_slotAfter hσ h0, Ratsol.Spec.toNat_ofNat_lt (by omega)]
  -- both fields read `x`
  have hlow : (x * 2 ^ 128 + x) / 2 ^ (8 * 0) % 2 ^ (8 * 16) = x := by
    rw [show 8 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, show 8 * 16 = 128 from rfl, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  have hhigh : (x * 2 ^ 128 + x) / 2 ^ (8 * 16) % 2 ^ (8 * 16) = x := by
    rw [show 8 * 16 = 128 from rfl, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 128),
      Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hx]
  rw [hlow, hhigh]

#assert_proved rangeDeployEstablishes

/-- The deployment of `solc`'s output for Range establishes the invariant of `Range.spec`. -/
theorem rangeDeploymentEstablishes :
    Ratsol.Spec.DeploymentEstablishes interface [.uint 128] rangeYul rangeCreationBytes
      rangeRuntimeBytes rangeSpec := by
  vc_deployment

#assert_proved rangeDeploymentEstablishes

end RatsolTest.Range
