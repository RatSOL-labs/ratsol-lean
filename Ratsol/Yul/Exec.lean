import Ratsol.Yul.StepLemmas
import Ratsol.Yul.UInt256

/-!
# `yul_exec`: symbolic execution by unfolding

`yul_exec` unfolds the EVMYulLean interpreter (`exec`, `eval`, primitive calls), the Yul state
accessors, and the state operations used by the supported subset, using the per-opcode lemmas in
`Ratsol.Yul.StepLemmas`. What remains is a goal about concrete or symbolic values that a follow-up
`simp` with problem-specific lemmas can close.

This is a single large `simp`. It works for straight-line fragments; a whole dispatcher exceeds
Lean's recursion limits and needs staged execution (future work).
-/

namespace Ratsol.Yul

macro "yul_exec" : tactic => `(tactic|
  simp [EvmYul.Yul.exec, EvmYul.Yul.eval, EvmYul.Yul.evalArgs, EvmYul.Yul.evalTail,
    EvmYul.Yul.execPrimCall, EvmYul.Yul.evalPrimCall, EvmYul.Yul.primCall,
    EvmYul.Yul.reverse', EvmYul.Yul.cons', EvmYul.Yul.multifill', EvmYul.Yul.head',
    EvmYul.Yul.execSwitchCases,
    EvmYul.Yul.Ast.FunctionDefinition.body, EvmYul.Yul.Ast.FunctionDefinition.params,
    EvmYul.Yul.State.initcall, EvmYul.Yul.State.executionEnv, EvmYul.Yul.State.toSharedState,
    EvmYul.Yul.State.sharedState, EvmYul.Yul.State.insert, EvmYul.Yul.State.multifill,
    EvmYul.Yul.State.lookup!, EvmYul.Yul.State.store, EvmYul.Yul.State.toMachineState,
    EvmYul.Yul.State.setSharedState, EvmYul.Yul.State.setMachineState, EvmYul.Yul.State.toState,
    EvmYul.Yul.execBinOp, EvmYul.Yul.execUnOp, EvmYul.Yul.executionEnvOp, EvmYul.Yul.unaryStateOp,
    EvmYul.Yul.binaryStateOp, EvmYul.Yul.binaryMachineStateOp,
    EvmYul.State.sload, EvmYul.State.lookupAccount, EvmYul.State.addAccessedStorageKey,
    EvmYul.Account.lookupStorage, Batteries.RBMap.findD, GetElem.getElem, Finmap.lookup_insert,
    Option.option,
    EvmYul.Yul.State.mkOk, EvmYul.Yul.State.setStore, EvmYul.Yul.State.reviveJump,
    EvmYul.Yul.State.overwrite?, EvmYul.Yul.callDispatcher, flip, EvmYul.State.calldataload])

end Ratsol.Yul
