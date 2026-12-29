import Ratsol.VC.Solver
import Ratsol.Yul.Elab
import Ratsol.Axioms
import RatsolTest.Token.Spec
import RatsolTest.Range.Spec

/-!
# `vc_solver` tests

`vc_solver` closes goals that `vc_loop` leaves open by asking cvc5 through lean-smt, whose proof is
rebuilt in Lean and checked by the kernel. Here:

- a contract written by hand, `Square`, whose function returns its `uint128` argument, with a
  specification that asks `result * result <= type(uint256).max`: a product of two unknowns, which
  `vc_omega` does not reason about. `vc_meets` alone leaves the goal open; with the option
  `ratsol.vc.solver`, it proves the specification (`square_meets`), with the standard axioms only.
  On a false specification (`type(uint128).max`), the report gives the solver's reason after the
  goal, and so it does when the solver runs out of its heartbeats (`ratsol.vc.solverHeartbeats`);
- goals in the form `vc_meets` leaves them: a product of storage words, a mapping entry under the
  collision freedom hypothesis with addresses as keys, and the words of two such entries;
- the simp set: lean-smt brings Mathlib's simp lemmas, which would leave goals of Token's `transfer`
  and Range's `frozen()` open; `vc_meets` runs its steps without them, so both specifications are
  still proved with the solver imported and asked for, as in the file `ratsol-core` writes, and the
  file's simp set is the full one again afterwards. It can do so only in a declaration that is not
  elaborated in parallel with the file, so every `vc_meets` here comes with
  `set_option Elab.async false`, and without it a theorem gets an error that says so;
- goals it does not close, each with its reason: a false goal (a model), and two goals whose proof
  lean-smt rebuilds wrongly, which the kernel rejects before the tactic closes anything.

Lake loads cvc5's library (`lean-cvc5`) for the modules that import `Ratsol.VC.Solver`; `lean` run by
hand needs `--load-dynlib` with it.
-/

namespace RatsolTest.VC.Solver

open EvmYul Ratsol.Spec Ratsol.Layout

/-- A runtime object written by hand: `square(uint128)` (selector 7) returns its argument, and reverts
    on a value or an argument wider than 128 bits. -/
def squareYul : String := "object \"Square\" {
  code { }
  object \"Square_deployed\" {
    code {
      mstore(64, 128)
      switch shr(224, calldataload(0))
      case 7 {
        if callvalue() { revert(0, 0) }
        let x := calldataload(4)
        if gt(x, 0xffffffffffffffffffffffffffffffff) { revert(0, 0) }
        mstore(128, x)
        return(128, 32)
      }
      default { revert(0, 0) }
    }
  }
}"

def squareCode : EvmYul.Yul.Ast.YulContract := yul_runtime% squareYul

def squareIface : Interface :=
  { contract := "Square"
    vars := []
    selectors := [("square(uint128)", 7)]
    unselected := [] }

def squareSpec : String := "spec Square {
  function square(uint128 x) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result * result <= type(uint256).max;
  }
}"

-- without the solver, the product is left open
/--
error: vc_meets: could not prove that squareCode meets the specification of Square.
-/
#guard_msgs (substring := true) in
set_option Elab.async false in
example : Meets squareIface squareCode squareSpec := by
  vc_meets

-- with the solver, the specification is proved
set_option ratsol.vc.solver true in
set_option Elab.async false in
theorem square_meets : Meets squareIface squareCode squareSpec := by
  vc_meets

#assert_proved square_meets

-- a false specification: the goal stays open, and the report says the solver found a model
/--
solver: the solver found a model of the hypotheses and the negated goal
-/
#guard_msgs (substring := true) in
set_option ratsol.vc.solver true in
set_option Elab.async false in
example : Meets squareIface squareCode "spec Square {
  function square(uint128 x) returns (uint256) {
    reverts_if msg.value != 0;
    ensures result * result <= type(uint128).max;
  }
}" := by
  vc_meets

-- out of the solver's heartbeats: the goal stays open with that reason, and the report is the usual
-- one, not a timeout of the proof
/--
square(uint128): when reverts_if does not hold, the call must end normally, return a value of type uint256 and ensures must hold; 1 goal left open:
-/
#guard_msgs (substring := true) in
set_option ratsol.vc.solver true in
set_option ratsol.vc.solverHeartbeats 1 in
set_option Elab.async false in
example : Meets squareIface squareCode squareSpec := by
  vc_meets

/--
solver: the solver ran out of heartbeats (see ratsol.vc.solverHeartbeats and maxHeartbeats)
-/
#guard_msgs (substring := true) in
set_option ratsol.vc.solver true in
set_option ratsol.vc.solverHeartbeats 1 in
set_option Elab.async false in
example : Meets squareIface squareCode squareSpec := by
  vc_meets

-- the steps' simp set has none of the simp lemmas only lean-smt brings, such as Mathlib's
-- `a % b = 0 ↔ b ∣ a`, which turns a bit test of Range into a divisibility the steps do not read
run_meta do
  let some sets ← Ratsol.VC.withoutSmtSimpSet | throwError "lean-smt is not imported"
  let o : Lean.Meta.Origin := .decl ``EuclideanDomain.mod_eq_zero
  unless sets.full.1.isLemma o && !sets.steps.1.isLemma o do
    throwError "the steps' simp set has the lemma"

-- Token and Range, proved with the solver imported and asked for
set_option maxHeartbeats 4000000 in
set_option ratsol.vc.solver true in
set_option Elab.async false in
theorem token_meets_with_solver :
    Meets RatsolTest.Token.interface RatsolTest.Token.tokenCode RatsolTest.Token.tokenSpec := by
  vc_meets

#assert_proved token_meets_with_solver

set_option maxHeartbeats 4000000 in
set_option ratsol.vc.solver true in
set_option Elab.async false in
theorem range_meets_with_solver :
    Meets RatsolTest.Range.interface RatsolTest.Range.rangeCode RatsolTest.Range.rangeSpec := by
  vc_meets

#assert_proved range_meets_with_solver

-- elaborated in parallel, the steps cannot run without lean-smt's simp lemmas: an error, not goals
-- left open in silence
/--
error: vc_meets: with lean-smt imported (Ratsol.VC.Solver), the proof must not be elaborated in parallel, so that its steps run without lean-smt's simp lemmas: put `set_option Elab.async false in` before the declaration
-/
#guard_msgs in
set_option Elab.async true in
theorem square_meets_in_parallel : Meets squareIface squareCode squareSpec := by
  vc_meets

-- after `vc_meets`, the file's simp set is the full one again
example (a b : Int) : a % b = 0 ↔ b ∣ a := by simp

-- a product of storage words
theorem word_product (σ : Storage)
    (h : slotWord σ (UInt256.ofNat 0) < 2 ^ 128) (h' : slotWord σ (UInt256.ofNat 1) < 2 ^ 128) :
    slotWord σ (UInt256.ofNat 0) * slotWord σ (UInt256.ofNat 1) < 2 ^ 256 := by
  vc_solver

#assert_proved word_product

-- different addresses have different entries, under collision freedom
theorem entries_differ (hinj : MappingSlotsInjective 1) (a b : AccountAddress) (h : a ≠ b) :
    mappingSlot (.ofNat 0) (.ofNat a.val) ≠ mappingSlot (.ofNat 0) (.ofNat b.val) := by
  vc_solver

#assert_proved entries_differ

-- the words of two entries of the same address are the same word, and an entry is no static slot
theorem entry_words (hinj : MappingSlotsInjective 1) (σ : Storage) (a b : AccountAddress)
    (h : a.val = b.val) (hw : slotWord σ (mappingSlot (.ofNat 0) (.ofNat a.val)) < 2 ^ 100) :
    slotWord σ (mappingSlot (.ofNat 0) (.ofNat b.val)) * slotWord σ (mappingSlot (.ofNat 0)
      (.ofNat a.val)) < 2 ^ 200 ∧ mappingSlot (.ofNat 0) (.ofNat a.val) ≠ .ofNat 0 := by
  vc_solver

#assert_proved entry_words

-- members of a struct in a mapping, read through a function on numbers
theorem member_words (hinj : MappingSlotsInjective 1) (hmembers : MemberSlotsInjective 1 2) (σ : Storage)
    (a b : AccountAddress) (h : a.val = b.val)
    (hw : slotWord σ (memberSlot (.ofNat 0) (.ofNat a.val) 1) < 2 ^ 100) :
    slotWord σ (memberSlot (.ofNat 0) (.ofNat b.val) 1) * slotWord σ (memberSlot (.ofNat 0)
      (.ofNat a.val) 1) < 2 ^ 200
      ∧ memberSlot (.ofNat 0) (.ofNat a.val) 1 ≠ mappingSlot (.ofNat 0) (.ofNat b.val) := by
  vc_solver

#assert_proved member_words

-- the signed value of an `int24`, by the sign, times a number
theorem signed_product (x y : Nat) (hx : x < 2 ^ 24) (hy : y < 10)
    (h : Ratsol.Math.signedValue 24 x < 0) : Ratsol.Math.signedValue 24 x * (y : Int) ≤ 0 := by
  vc_solver

#assert_proved signed_product

-- a false goal: a model
/--
error: the solver found a model of the hypotheses and the negated goal (the goal may be false, or the steps that put it in the solver's language lost what proves it)
-/
#guard_msgs in
example (a : Nat) (h : a < 10) : a < 5 := by
  vc_solver

-- squares are monotone: lean-smt rebuilds a proof the kernel rejects, so nothing is closed
/--
error: the kernel rejected the proof rebuilt from the solver's
-/
#guard_msgs (substring := true) in
example (x y : Nat) (h : x ≤ y) : x * x ≤ y * y := by
  vc_solver

-- solc's overflow check of a multiplication, `y ≤ (2 ^ 256 - 1) / x`: lean-smt rebuilds a proof the
-- kernel rejects, so nothing is closed
/--
error: the kernel rejected the proof rebuilt from the solver's
-/
#guard_msgs (substring := true) in
example (x y : Nat) (hx : x ≠ 0) (h : y ≤ (2 ^ 256 - 1) / x) : x * y < 2 ^ 256 := by
  vc_solver

end RatsolTest.VC.Solver
