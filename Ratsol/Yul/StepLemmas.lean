import EvmYul.Yul.Interpreter

/-!
# Per-opcode unfolding lemmas for the Yul semantics

`EvmYul.step` is one large match over every opcode. Unfolding it whole inside `simp` times out,
so each opcode used by the supported subset gets its own lemma, proved by `rfl`.
The right-hand sides use the public `EvmYul.Yul.*` helpers, because the `dispatch*` helpers in
EVMYulLean are private.
-/

namespace Ratsol.Yul

open EvmYul EvmYul.Operation

@[simp] theorem step_ADD : step (τ := .Yul) ADD none = Yul.execBinOp UInt256.add := rfl
@[simp] theorem step_SUB : step (τ := .Yul) SUB none = Yul.execBinOp UInt256.sub := rfl
@[simp] theorem step_MUL : step (τ := .Yul) MUL none = Yul.execBinOp UInt256.mul := rfl
@[simp] theorem step_DIV : step (τ := .Yul) DIV none = Yul.execBinOp UInt256.div := rfl
@[simp] theorem step_SDIV : step (τ := .Yul) SDIV none = Yul.execBinOp UInt256.sdiv := rfl
@[simp] theorem step_MOD : step (τ := .Yul) MOD none = Yul.execBinOp UInt256.mod := rfl
@[simp] theorem step_SMOD : step (τ := .Yul) SMOD none = Yul.execBinOp UInt256.smod := rfl
@[simp] theorem step_EXP : step (τ := .Yul) EXP none = Yul.execBinOp UInt256.exp := rfl
@[simp] theorem step_SIGNEXTEND : step (τ := .Yul) SIGNEXTEND none = Yul.execBinOp UInt256.signextend := rfl
@[simp] theorem step_ADDMOD : step (τ := .Yul) ADDMOD none = Yul.execTriOp UInt256.addMod := rfl
@[simp] theorem step_MULMOD : step (τ := .Yul) MULMOD none = Yul.execTriOp UInt256.mulMod := rfl
@[simp] theorem step_LT : step (τ := .Yul) LT none = Yul.execBinOp UInt256.lt := rfl
@[simp] theorem step_GT : step (τ := .Yul) GT none = Yul.execBinOp UInt256.gt := rfl
@[simp] theorem step_SLT : step (τ := .Yul) SLT none = Yul.execBinOp UInt256.slt := rfl
@[simp] theorem step_SGT : step (τ := .Yul) SGT none = Yul.execBinOp UInt256.sgt := rfl
@[simp] theorem step_EQ : step (τ := .Yul) EQ none = Yul.execBinOp UInt256.eq := rfl
@[simp] theorem step_ISZERO : step (τ := .Yul) ISZERO none = Yul.execUnOp UInt256.isZero := rfl
@[simp] theorem step_AND : step (τ := .Yul) AND none = Yul.execBinOp UInt256.land := rfl
@[simp] theorem step_OR : step (τ := .Yul) OR none = Yul.execBinOp UInt256.lor := rfl
@[simp] theorem step_XOR : step (τ := .Yul) XOR none = Yul.execBinOp UInt256.xor := rfl
@[simp] theorem step_BYTE : step (τ := .Yul) BYTE none = Yul.execBinOp UInt256.byteAt := rfl
@[simp] theorem step_NOT : step (τ := .Yul) NOT none = Yul.execUnOp UInt256.lnot := rfl
@[simp] theorem step_SHL : step (τ := .Yul) SHL none = Yul.execBinOp (flip UInt256.shiftLeft) := rfl
@[simp] theorem step_SHR : step (τ := .Yul) SHR none = Yul.execBinOp (flip UInt256.shiftRight) := rfl
@[simp] theorem step_SAR : step (τ := .Yul) SAR none = Yul.execBinOp UInt256.sar := rfl
@[simp] theorem step_POP : step (τ := .Yul) POP none = λ s _ ↦ .ok (s, none) := rfl
@[simp] theorem step_CALLER : step (τ := .Yul) CALLER none =
    Yul.executionEnvOp (.ofNat ∘ Fin.val ∘ ExecutionEnv.source) := rfl
@[simp] theorem step_ADDRESS : step (τ := .Yul) ADDRESS none =
    Yul.executionEnvOp (.ofNat ∘ Fin.val ∘ ExecutionEnv.codeOwner) := rfl
@[simp] theorem step_CALLVALUE : step (τ := .Yul) CALLVALUE none =
    Yul.executionEnvOp ExecutionEnv.weiValue := rfl
@[simp] theorem step_CALLDATALOAD : step (τ := .Yul) CALLDATALOAD none =
    Yul.unaryStateOp (λ s v ↦ (s, EvmYul.State.calldataload s v)) := rfl
@[simp] theorem step_CALLDATASIZE : step (τ := .Yul) CALLDATASIZE none =
    Yul.executionEnvOp (.ofNat ∘ ByteArray.size ∘ ExecutionEnv.calldata) := rfl
@[simp] theorem step_MSTORE : step (τ := .Yul) MSTORE none =
    Yul.binaryMachineStateOp MachineState.mstore := rfl
@[simp] theorem step_MLOAD : step (τ := .Yul) MLOAD none = λ s lits ↦
    match lits with
    | [a] =>
      let (v, ms) := s.toSharedState.toMachineState.mload a
      .ok (s.setMachineState ms, some v)
    | _ => .error .InvalidArguments := rfl
@[simp] theorem step_KECCAK256 : step (τ := .Yul) KECCAK256 none =
    Yul.binaryMachineStateOp' MachineState.keccak256 := rfl
@[simp] theorem step_SLOAD : step (τ := .Yul) SLOAD none = Yul.unaryStateOp EvmYul.State.sload := rfl
@[simp] theorem step_SSTORE : step (τ := .Yul) SSTORE none = Yul.binaryStateOp EvmYul.State.sstore := rfl
@[simp] theorem step_STOP : step (τ := .Yul) STOP none = λ s _ ↦
    .error (Yul.Exception.YulHalt s ⟨0⟩) := rfl
@[simp] theorem step_CALLDATACOPY : step (τ := .Yul) CALLDATACOPY none =
    Yul.ternaryCopyOp .calldatacopy := rfl
@[simp] theorem step_MCOPY : step (τ := .Yul) MCOPY none =
    Yul.ternaryMachineStateOp MachineState.mcopy := rfl
@[simp] theorem step_REVERT : step (τ := .Yul) REVERT none = λ s lits ↦
    match Yul.binaryMachineStateOp MachineState.evmRevert s lits with
    | .error e => .error e
    | .ok (s, _) => .error (Yul.Exception.Revert s.toSharedState.H_return) := rfl
@[simp] theorem step_INVALID : step (τ := .Yul) INVALID none = λ _ _ ↦
    .error Yul.Exception.InvalidInstruction := rfl
@[simp] theorem step_RETURN : step (τ := .Yul) RETURN none = λ s lits ↦
    match Yul.binaryMachineStateOp MachineState.evmReturn s lits with
    | .error e => .error e
    | .ok (s, v) => .error (Yul.Exception.YulHalt s (v.getD ⟨1⟩)) := rfl

/-! Events: `log0` to `log4` append to the transaction's log. -/

@[simp] theorem step_LOG0 : step (τ := .Yul) LOG0 none = λ s lits ↦
    match lits with
    | [a, b] => .ok (s.setSharedState (s.toSharedState.logOp a b #[]), none)
    | _ => .ok (s, none) := rfl
@[simp] theorem step_LOG1 : step (τ := .Yul) LOG1 none = λ s lits ↦
    match lits with
    | [a, b, c] => .ok (s.setSharedState (s.toSharedState.logOp a b #[c]), none)
    | _ => .ok (s, none) := rfl
@[simp] theorem step_LOG2 : step (τ := .Yul) LOG2 none = λ s lits ↦
    match lits with
    | [a, b, c, d] => .ok (s.setSharedState (s.toSharedState.logOp a b #[c, d]), none)
    | _ => .ok (s, none) := rfl
@[simp] theorem step_LOG3 : step (τ := .Yul) LOG3 none = λ s lits ↦
    match lits with
    | [a, b, c, d, e] => .ok (s.setSharedState (s.toSharedState.logOp a b #[c, d, e]), none)
    | _ => .ok (s, none) := rfl
@[simp] theorem step_LOG4 : step (τ := .Yul) LOG4 none = λ s lits ↦
    match lits with
    | [a, b, c, d, e, f] => .ok (s.setSharedState (s.toSharedState.logOp a b #[c, d, e, f]), none)
    | _ => .ok (s, none) := rfl

/-! Creation code: the builtins that read the bytes of the code being run. -/

@[simp] theorem step_CODESIZE : step (τ := .Yul) CODESIZE none =
    Yul.executionEnvOp (.ofNat ∘ ByteArray.size ∘ ExecutionEnv.codeBytes) := rfl
@[simp] theorem step_CODECOPY : step (τ := .Yul) CODECOPY none = Yul.ternaryCopyOp .yulCodeCopy := rfl
@[simp] theorem step_DATASIZE : step (τ := .Yul) DATASIZE none = Yul.dataObjectOp DataObject.size := rfl
@[simp] theorem step_DATAOFFSET : step (τ := .Yul) DATAOFFSET none =
    Yul.dataObjectOp DataObject.offset := rfl
@[simp] theorem step_DATACOPY : step (τ := .Yul) DATACOPY none = Yul.ternaryCopyOp .yulCodeCopy := rfl

/-! Immutables: creation code sets them, runtime code reads them. -/

@[simp] theorem step_SETIMMUTABLE : step (τ := .Yul) SETIMMUTABLE none = Yul.setImmutableOp := rfl
@[simp] theorem step_LOADIMMUTABLE : step (τ := .Yul) LOADIMMUTABLE none = Yul.loadImmutableOp := rfl

end Ratsol.Yul
