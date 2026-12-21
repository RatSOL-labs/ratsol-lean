import Ratsol.Spec.Term

/-!
# Meaning of specification terms

`Term.eval` and `Formula.holds` unfold by `rfl` (they are structurally recursive), which is what lets
the kernel compare a translated specification with a statement written by hand.
-/

namespace RatsolTest.Spec.Term

open EvmYul Ratsol.Spec Ratsol.Layout

example (env : Env) : (Term.add (.lit 1) .sender).eval env = 1 + (env.caller.val : Int) := rfl

-- `old` reads the storage before the call, otherwise the storage after it.
example (env : Env) : (Term.word true 2).eval env = (slotWord env.pre (.ofNat 2) : Int) := rfl
example (env : Env) : (Term.field false ⟨1, 20, 1⟩).eval env
    = ((⟨1, 20, 1⟩ : Field).get (slotWord env.post (.ofNat 1)) : Int) := rfl

-- `m[k]` reads the word at `mappingSlot`.
example (env : Env) : (Term.entry true 0 .sender).eval env
    = (slotWord env.pre (mappingSlot (.ofNat 0) (.ofNat env.caller.val)) : Int) := rfl

-- A `forall` binds a number below its bound; `bound 0` is the innermost variable.
example (env : Env) : (Formula.all 5 (.lt (.bound 0) (.param 1))).holds env
    ↔ ∀ x : Nat, x < 5 → (x : Int) < env.args.getD 1 0 := Iff.rfl

-- A `bool` is true when it is not zero.
example (env : Env) : (Formula.isTrue .result).holds env ↔ (env.result : Int) ≠ 0 := Iff.rfl

end RatsolTest.Spec.Term
