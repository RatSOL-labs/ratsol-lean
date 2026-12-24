import Ratsol.Replay.Eval
import Ratsol.Axioms

/-!
# A specification on one concrete call

`Term.value?` and `Formula.truth?` on small formulas, checked by the kernel: three-valued
connectives, `c ? a : b` with an unknown condition, and `forall`, decided exactly over a small type
and by its candidates over a large one.
-/

namespace RatsolTest.Replay.Eval

open EvmYul Ratsol.Spec

/-- A call with empty storage, caller 7, value 0 and arguments `[3, 4]`. -/
def env : Env := ⟨∅, ∅, 7, .ofNat 0, [3, 4], [], 0, []⟩

/-- `forall (address x) x == 5`: false, but only a candidate can show it. -/
def allFive : Formula := .all (2 ^ 160) (.eq (.bound 0) (.lit 5))

example : allFive.truth? [] env = none := rfl
example : allFive.truth? [5] env = none := rfl
example : allFive.truth? [5, 6] env = some false := rfl
-- a candidate that is not an address is not tried
example : allFive.truth? [2 ^ 160] env = none := rfl

-- over `bool` every value is tried
example : (Formula.all 2 (.le (.bound 0) (.lit 1))).truth? [] env = some true := rfl
example : (Formula.all 2 (.eq (.bound 0) (.lit 0))).truth? [] env = some false := rfl

-- three-valued connectives: a known side can decide them
example : (Formula.and .ff allFive).truth? [] env = some false := rfl
example : (Formula.and .tt allFive).truth? [] env = none := rfl
example : (Formula.or allFive .tt).truth? [] env = some true := rfl
example : (Formula.imp .ff allFive).truth? [] env = some true := rfl
example : (Formula.imp allFive .tt).truth? [] env = some true := rfl
example : (Formula.not allFive).truth? [] env = none := rfl
example : (Formula.iff allFive .tt).truth? [] env = none := rfl

-- numbers are integers: `3 - 4` is `-1`
example : (Term.sub (.param 0) (.param 1)).value? [] env = some (-1) := rfl
example : (Formula.lt (.sub (.param 0) (.param 1)) (.lit 0)).truth? [] env = some true := rfl
example : (Term.ite allFive (.lit 1) (.lit 2)).value? [] env = none := rfl
example : (Term.ite (.eq .sender (.lit 7)) (.lit 1) (.lit 2)).value? [] env = some 1 := rfl

#assert_proved Ratsol.Spec.Term.value?_sound
#assert_proved Ratsol.Spec.Formula.truth?_sound

end RatsolTest.Replay.Eval
