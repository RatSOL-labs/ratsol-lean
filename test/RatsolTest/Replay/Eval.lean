import Ratsol.Replay.Eval
import Ratsol.Axioms

/-!
# A specification on one concrete call

`Term.value?` and `Formula.truth?` on small formulas, checked by the kernel: three-valued
connectives, `c ? a : b` with an unknown condition, `forall`, decided exactly over a small type
and by its candidates over a large one, and `sum(m)` on an empty storage, which needs the mapping to
be one of the hypothesis' slots. Sums on storage with entries need keccak256, which the kernel does
not compute: `lake exe counterexampleReplays` checks them.
-/

namespace RatsolTest.Replay.Eval

open EvmYul Ratsol.Spec

/-- A call with empty storage, caller 7, value 0 and arguments `[3, 4]`. -/
def env : Env := ⟨∅, ∅, 7, .ofNat 0, [3, 4], [], [], [], 5, ∅⟩

/-- `forall (address x) x == 5`: false, but only a candidate can show it. -/
def allFive : Formula := .all (2 ^ 160) (.eq (.bound 0) (.lit 5))

example : allFive.truth? 0 1 [] env = none := rfl
example : allFive.truth? 0 1 [5] env = none := rfl
example : allFive.truth? 0 1 [5, 6] env = some false := rfl
-- a candidate that is not an address is not tried
example : allFive.truth? 0 1 [2 ^ 160] env = none := rfl

-- over `bool` every value is tried
example : (Formula.all 2 (.le (.bound 0) (.lit 1))).truth? 0 1 [] env = some true := rfl
example : (Formula.all 2 (.eq (.bound 0) (.lit 0))).truth? 0 1 [] env = some false := rfl

-- three-valued connectives: a known side can decide them
example : (Formula.and .ff allFive).truth? 0 1 [] env = some false := rfl
example : (Formula.and .tt allFive).truth? 0 1 [] env = none := rfl
example : (Formula.or allFive .tt).truth? 0 1 [] env = some true := rfl
example : (Formula.imp .ff allFive).truth? 0 1 [] env = some true := rfl
example : (Formula.imp allFive .tt).truth? 0 1 [] env = some true := rfl
example : (Formula.not allFive).truth? 0 1 [] env = none := rfl
example : (Formula.iff allFive .tt).truth? 0 1 [] env = none := rfl

-- numbers are integers: `3 - 4` is `-1`
example : (Term.sub (.param 0) (.param 1)).value? 0 1 [] env = some (-1) := rfl
example : (Formula.lt (.sub (.param 0) (.param 1)) (.lit 0)).truth? 0 1 [] env = some true := rfl
example : (Term.div (.param 1) (.param 0)).value? 0 1 [] env = some 1 := rfl
example : (Term.mod (.lit 11) (.param 1)).value? 0 1 [] env = some 3 := rfl
example : (Term.div (.sub (.lit 0) (.lit 7)) (.lit 2)).value? 0 1 [] env = some (-3) := rfl
example : (Term.mod (.sub (.lit 0) (.lit 7)) (.lit 2)).value? 0 1 [] env = some (-1) := rfl
example : (Term.pow (.param 1) (.param 0)).value? 0 1 [] env = some 64 := rfl
-- too large to write down
example : (Term.pow (.lit 2) (.lit (2 ^ 200))).value? 0 1 [] env = none := rfl
#guard ((Term.pow (.pow (.lit 2) (.lit 4096)) (.lit 4096)).value? 0 1 [] env).isNone
example : (Term.div (.param 0) (.lit 0)).value? 0 1 [] env = some 0 := rfl
example : (Term.div (.param 0) (.ite allFive (.lit 1) (.lit 2))).value? 0 1 [] env = none := rfl
example : (Term.ite allFive (.lit 1) (.lit 2)).value? 0 1 [] env = none := rfl
example : (Term.ite (.eq .sender (.lit 7)) (.lit 1) (.lit 2)).value? 0 1 [] env = some 1 := rfl

-- the sum of the mapping at slot 0 over an empty storage, with one slot in the hypothesis: 0
example : (Term.sum false 0).value? 1 1 [7] env = some 0 := by decide
-- a mapping at slot 1 is not one of the hypothesis' slots: unknown
example : (Term.sum false 1).value? 1 1 [7] env = none := by decide
example : (Formula.eq (.sum true 0) (.lit 0)).truth? 1 1 [] env = some true := by decide

-- an entry of a mapping inside a mapping, on an empty storage
example : (Term.nested true 0 .sender (.param 0)).value? 1 1 [] env = some 0 := rfl
-- its slot is taken to be apart from the others for keys among the candidates and the hypothesis' slots
example : (Formula.apart 1 0 .sender (.param 0)).truth? 1 1 [7, 3] env = some true := by decide
example : (Formula.apart 1 0 .sender (.param 0)).truth? 1 1 [7] env = none := by decide
example : (Formula.apart 1 1 .sender (.param 0)).truth? 1 1 [7, 3] env = none := by decide

#assert_proved Ratsol.Replay.sumOver?_sound
#assert_proved Ratsol.Spec.Term.value?_sound
#assert_proved Ratsol.Spec.Formula.truth?_sound

end RatsolTest.Replay.Eval
