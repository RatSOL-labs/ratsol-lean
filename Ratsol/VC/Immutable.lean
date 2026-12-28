import EvmYul.Yul.Interpreter
import Ratsol.Spec.Lemmas

/-!
# Immutables during symbolic execution

`loadimmutable(name)` reads a word that nothing in the runtime code changes: `slotWord` of the values of
the immutables, the form in which a specification reads it too. `setimmutable(offset, name, value)` in
creation code changes that word only, so what the deployment leaves for a name is the last value set
(`Ratsol.Spec.slotWord_insert`).
-/

namespace Ratsol.VC

open EvmYul EvmYul.Yul Ratsol.Spec

theorem loadImmutableOp_apply (s : Yul.State) (name : UInt256) :
    loadImmutableOp s [name]
      = .ok (s, some (.ofNat (slotWord s.executionEnv.immutables name))) := by
  rw [← getD_find?_eq_slotWord]
  rfl

theorem setImmutableOp_apply (s : Yul.State) (offset name value : UInt256) :
    setImmutableOp s [offset, name, value]
      = .ok (s.setSharedState { s.toSharedState with
          executionEnv := { s.toSharedState.executionEnv with
            immutables := s.toSharedState.executionEnv.immutables.insert name value } }, none) := rfl

end Ratsol.VC
