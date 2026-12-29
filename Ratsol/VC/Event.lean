import EvmYul.SharedStateOps

/-!
# Events during symbolic execution

`log0` to `log4` append an entry to the transaction's log: the contract's address, the topics (the
hash of the event's signature, and its `indexed` arguments) and the data, which `solc` writes to free
memory first. No opcode reads the log, so an event changes neither the storage, nor the returned
bytes, nor whether the call reverts. Only a specification's `emits` clauses speak of it
(`Ratsol.VC.Emit`).

`logOp_eq` states that: the log is left as `loggedSubstate`, which `vc_simp` does not look inside
(`keepLog`), and only the active words of memory are followed, because `mload` depends on them.
-/

namespace Ratsol.VC

open EvmYul

/-- The substate after `log0(p, n)` to `log4(p, n, …)` with the topics `topics`. -/
def loggedSubstate (s : SharedState .Yul) (p n : UInt256) (topics : Array UInt256) : Substate :=
  (s.logOp p n topics).substate

/-- What an event does to the state: it appends to the log, and makes the active memory cover its
    data. -/
theorem logOp_eq (s : SharedState .Yul) (p n : UInt256) (topics : Array UInt256) :
    s.logOp p n topics = { s with
      substate := loggedSubstate s p n topics
      activeWords := .ofNat (MachineState.M s.activeWords.toNat p.toNat n.toNat) } := rfl

/-- `simp` does not look inside `loggedSubstate`. -/
simproc_decl keepLog (loggedSubstate _ _ _ _) := fun e => return .done { expr := e }

end Ratsol.VC
