import Ratsol.Spec.Term

/-!
# Meaning of specification terms

`Term.eval` and `Formula.holds` unfold by `rfl` (they are structurally recursive), which is what lets
the kernel compare a translated specification with a statement written by hand.
-/

namespace RatsolTest.Spec.Term

open EvmYul Ratsol.Spec Ratsol.Layout

example (env : Env) : (Term.add (.lit 1) .sender).eval env = 1 + (env.caller.val : Int) := rfl

-- `/` rounds toward zero and `%` has the sign of the dividend, as in Solidity; a zero divisor gives 0
-- and the dividend.
example (env : Env) : (Term.div (.lit 7) (.lit 2)).eval env = 3 := rfl
example (env : Env) : (Term.mod (.lit 7) (.lit 2)).eval env = 1 := by simp [Term.eval]
example (env : Env) : (Term.div (.sub (.lit 0) (.lit 7)) (.lit 2)).eval env = -3 := rfl
example (env : Env) : (Term.mod (.sub (.lit 0) (.lit 7)) (.lit 2)).eval env = -1 := rfl
example (env : Env) : (Term.div (.lit 7) (.sub (.lit 0) (.lit 2))).eval env = -3 := rfl
example (env : Env) : (Term.mod (.lit 7) (.sub (.lit 0) (.lit 2))).eval env = 1 := rfl
example (env : Env) : (Term.div (.lit 7) (.lit 0)).eval env = 0 := rfl
example (env : Env) : (Term.mod (.lit 7) (.lit 0)).eval env = 7 := by simp [Term.eval]

-- `**` never wraps around; a negative exponent gives 1.
example (env : Env) : (Term.pow (.lit 2) (.lit 256)).eval env = 2 ^ 256 := by simp [Term.eval]
example (env : Env) : (Term.pow (.sub (.lit 0) (.lit 2)) (.lit 3)).eval env = -8 := by
  simp [Term.eval]
example (env : Env) : (Term.pow (.lit 0) (.lit 0)).eval env = 1 := by simp [Term.eval]
example (env : Env) : (Term.pow (.lit 2) (.sub (.lit 0) (.lit 1))).eval env = 1 := by
  simp [Term.eval]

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
example (env : Env) : (Formula.isTrue (.result 0)).holds env ↔ (env.results.getD 0 0 : Int) ≠ 0 := Iff.rfl

-- An `intN` is the integer its bits stand for in two's complement.
example (env : Env) : (Term.signed 24 (.result 0)).eval env
    = Ratsol.Math.signedValue 24 (env.results.getD 0 0 : Int).toNat := rfl
example : [0, 2 ^ 23 - 1, 2 ^ 23, 2 ^ 24 - 1].map (Ratsol.Math.signedValue 24)
    = [0, 8388607, -8388608, -1] := by decide

end RatsolTest.Spec.Term
