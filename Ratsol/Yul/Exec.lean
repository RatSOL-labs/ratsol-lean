import Ratsol.Yul.StepLemmas
import Ratsol.Yul.UInt256
import Ratsol.Yul.Storage
import Ratsol.Yul.Memory
import Ratsol.Layout.Mapping

/-!
# `yul_exec`: symbolic execution by unfolding

`yul_exec` unfolds the EVMYulLean interpreter (`exec`, `eval`, primitive calls), the Yul state
accessors, and the state operations used by the supported subset, using the per-opcode lemmas in
`Ratsol.Yul.StepLemmas`. What remains is a goal about concrete or symbolic values that a follow-up
`simp` with problem-specific lemmas can close.

This is a single `simp` call. With the literal arithmetic of `Ratsol.Yul.UInt256`, the decidable
side conditions, and the `RBMap` comparators of `Ratsol.Yul.Storage`, it runs Owner's whole
dispatcher in a few seconds. Calls of Yul functions are unfolded too: the function is looked up in
the contract's function table, its body runs in a fresh variable scope, and `leave` ends it.

`mapping_exec` is `yul_exec` with the memory and `keccak256` lemmas of `Ratsol.Yul.Memory`, for code
that computes mapping slots.
-/

namespace Ratsol.Yul

/-- The default Yul state is `Ok` with default parts. `State.initcall` uses it, and `simp` does not
unfold the `Inhabited` instance by itself. -/
theorem State.default_eq : (default : EvmYul.Yul.State) = .Ok default default := rfl

/-- `yul_exec` and `yul_exec [extra lemmas]`. Side conditions of the rewrite lemmas are closed by
`decide` (e.g. `"value" ≠ "_2"` for `Finmap.lookup_insert_of_ne`: `simp`'s default discharger does not
see through `Identifier`), or otherwise by `simp`. -/
syntax (name := yulExec) "yul_exec" : tactic
syntax (name := yulExecWith) "yul_exec" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

/-- `yul_exec_core (config := …) (disch := …) [extra lemmas]`: `yul_exec` with another `simp`
configuration and, optionally, another discharger for the side conditions. -/
syntax (name := yulExecCore) "yul_exec_core" Lean.Parser.Tactic.optConfig
  (Lean.Parser.Tactic.discharger)? " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| yul_exec) => `(tactic| yul_exec [Option.option])
  | `(tactic| yul_exec [$extra,*]) => `(tactic|
      yul_exec_core (config := { maxSteps := 2000000 }) [$extra,*])
  | `(tactic| yul_exec_core $cfg $[$d]? []) => `(tactic| yul_exec_core $cfg $[$d]? [Option.option])
  | `(tactic| yul_exec_core $cfg $[$d]? [$extra,*]) => do
    let d ← d.getDM `(Lean.Parser.Tactic.discharger| (disch := first | decide | simp))
    `(tactic|
      simp $cfg $d:discharger [$extra,*, EvmYul.Yul.exec, EvmYul.Yul.eval, EvmYul.Yul.evalArgs, EvmYul.Yul.evalTail,
    EvmYul.Yul.execPrimCall, EvmYul.Yul.evalPrimCall, EvmYul.Yul.primCall,
    EvmYul.Yul.reverse', EvmYul.Yul.cons', EvmYul.Yul.multifill', EvmYul.Yul.head',
    EvmYul.Yul.execSwitchCases,
    EvmYul.Yul.Ast.FunctionDefinition.body, EvmYul.Yul.Ast.FunctionDefinition.params,
    EvmYul.Yul.Ast.FunctionDefinition.rets, EvmYul.Yul.call, EvmYul.Yul.evalCall, EvmYul.Yul.execCall,
    EvmYul.Yul.State.revive,
    EvmYul.Yul.State.initcall, EvmYul.Yul.State.executionEnv, EvmYul.Yul.State.toSharedState,
    EvmYul.Yul.State.sharedState, EvmYul.Yul.State.insert, EvmYul.Yul.State.multifill,
    EvmYul.Yul.State.lookup!, EvmYul.Yul.State.store, EvmYul.Yul.State.toMachineState,
    EvmYul.Yul.State.setSharedState, EvmYul.Yul.State.setMachineState, EvmYul.Yul.State.toState,
    EvmYul.Yul.execBinOp, EvmYul.Yul.execUnOp, EvmYul.Yul.executionEnvOp, EvmYul.Yul.unaryStateOp,
    EvmYul.Yul.binaryStateOp, EvmYul.Yul.binaryMachineStateOp, EvmYul.Yul.binaryMachineStateOp',
    EvmYul.State.sload, EvmYul.State.lookupAccount, EvmYul.State.addAccessedStorageKey,
    EvmYul.Account.lookupStorage, RBTree.RBMap.findD, GetElem.getElem, Finmap.lookup_insert,
    GetElem?.getElem!, GetElem?.getElem?, decidableGetElem?, Ratsol.Yul.State.default_eq,
    Option.option,
    EvmYul.Yul.State.mkOk, EvmYul.Yul.State.setStore, EvmYul.Yul.State.reviveJump,
    EvmYul.Yul.State.setBreak, EvmYul.Yul.State.setContinue, EvmYul.Yul.State.setLeave,
    EvmYul.Yul.State.overwrite?, EvmYul.Yul.callDispatcher, flip, EvmYul.State.calldataload,
    Finmap.lookup_insert_of_ne, Option.get!_some, RBTree.RBMap.find?_insert,
    EvmYul.State.sstore, EvmYul.Yul.State.setState, EvmYul.State.setAccount, RBTree.RBMap.find!])

/-- `mapping_exec [extra lemmas]`: `yul_exec` with the memory and `keccak256` lemmas for `solc`'s
mapping slot computation (`mstore(0, k)`, `mstore(32, p)`, `keccak256(0, 64)`), which leave
`mappingSlot p k` (`Ratsol.Layout.mappingSlot`). -/
syntax (name := mappingExec) "mapping_exec" " [" Lean.Parser.Tactic.simpArg,* "]" : tactic

macro_rules
  | `(tactic| mapping_exec [$extra,*]) => `(tactic|
      yul_exec [$extra,*, mstore_memory_eq, keccak256_fst, keccak256_memory, write_empty_64,
        write_words_0, write_words_32, read_words_64, Ratsol.Layout.mappingSlot_fold])

end Ratsol.Yul
