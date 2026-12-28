import RatsolTest.Spec.Statement
import Ratsol.VC.Meets
import Ratsol.Axioms

/-!
# `establishes_goal` tests

`establishes_goal` turns `Establishes i params deploy text` into the statement about a deployment
that the specification asks for, unfolded. Here, for a deployment `deploy` that is a variable:
with a mapping, a ghost variable and a constructor parameter (`ledgerText`), the goal assumes
collision freedom, quantifies over the caller, the value and the argument, and asks for the
invariant with the ghost variable at its initial value; without an invariant there is nothing to
show. A specification that does not check, one that depends on local variables, and a goal that is
not `Establishes` are errors; the other goals stay, and the goal keeps its name.

The proofs about the examples' creation code are in `<Example>/Constructor.lean`.
-/

namespace RatsolTest.VC.Establishes

open EvmYul Ratsol.Yul Ratsol.Spec RatsolTest.Spec.Statement

-- the goal for a specification with a mapping, a ghost variable `paid = 3` and an invariant, for a
-- deployment with one `uint256` argument, proved from what the deployment leaves
/--
trace: deploy : AccountAddress → UInt256 → List ℕ → Outcome
h :
  ∀ (caller : AccountAddress) (value : UInt256) (s : ℕ) (σ : Storage),
    storageAfter (deploy caller value [s]) = some σ →
      ↑(Ratsol.Ghost.mappingSum (slotWord σ) 0) + 3 = ↑(slotWord σ (UInt256.ofNat 1))
⊢ Ratsol.Layout.MappingSlotsInjective 2 →
    ∀ (caller : AccountAddress) (value : UInt256),
      ∀ x < 2 ^ 256,
        ∀ (σ : Storage),
          storageAfter (deploy caller value [x]) = some σ →
            ↑(Ratsol.Ghost.mappingSum (slotWord σ) 0) + 3 = ↑(slotWord σ (UInt256.ofNat 1))
-/
#guard_msgs in
example (deploy : AccountAddress → UInt256 → List Nat → Outcome)
    (h : ∀ caller value s σ, storageAfter (deploy caller value [s]) = some σ →
      (Ratsol.Ghost.mappingSum (slotWord σ) 0 : Int) + 3 = slotWord σ (.ofNat 1)) :
    Establishes ledgerIface [.uint 256] deploy ledgerText := by
  establishes_goal
  trace_state
  intro _ caller value s _ σ hσ
  exact h caller value s σ hσ

def plainIface : Interface :=
  { contract := "C"
    vars := [⟨"t", .uint 256⟩]
    selectors := [("f()", 7)]
    unselected := [] }

-- without an invariant, any deployment establishes it
example (deploy : AccountAddress → UInt256 → List Nat → Outcome) :
    Establishes plainIface [] deploy "spec C { function f() { } }" := by
  establishes_goal
  intros
  trivial

-- an invariant on a state variable, with no mapping and no constructor parameter; the proof the
-- tactic builds, with the kernel's evaluation of `checkText`, uses the standard axioms only
theorem plain_establishes (deploy : AccountAddress → UInt256 → List Nat → Outcome)
    (h : ∀ caller value σ, storageAfter (deploy caller value []) = some σ →
      slotWord σ (.ofNat 0) = 5) :
    Establishes plainIface [] deploy "spec C { invariant t == 5; function f() { } }" := by
  establishes_goal
  intro caller value σ hσ
  rw [h caller value σ hσ]
  rfl

#assert_proved plain_establishes

/--
error: the specification does not check against the interface: line 1, column 6: this specification is for 'D', but the contract is 'C'
-/
#guard_msgs in
example (deploy : AccountAddress → UInt256 → List Nat → Outcome) :
    Establishes plainIface [] deploy "spec D { }" := by
  establishes_goal

/--
error: the interface and the specification must not depend on local variables:
  checkText plainIface t
-/
#guard_msgs in
example (deploy : AccountAddress → UInt256 → List Nat → Outcome) (t : String) :
    Establishes plainIface [] deploy t := by
  establishes_goal

/--
error: the goal is not `Establishes interface params deploy text self`:
  True
-/
#guard_msgs in
example : True := by
  establishes_goal

-- the other goals stay, and the goal keeps its name
example (deploy : AccountAddress → UInt256 → List Nat → Outcome) :
    Establishes plainIface [] deploy "spec C { function f() { } }" ∧ True := by
  refine ⟨?deployment, ?_⟩
  establishes_goal
  case deployment =>
    intros
    trivial
  trivial

end RatsolTest.VC.Establishes
