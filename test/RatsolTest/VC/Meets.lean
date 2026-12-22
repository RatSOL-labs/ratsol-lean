import RatsolTest.Owner.VC
import Ratsol.VC.Meets

/-!
# `meets_goals` and `vc_meets` tests

On Owner, `meets_goals` gives one goal per function, tagged with its signature and stated as the
specification's statement: the proofs of the statements written out in `Owner/Spec.lean` close them.
A specification that does not check, and a goal that is not `Meets`, are errors.

`vc_meets` proves Owner's specification with nothing written for Owner. On `OwnerBuggy`, whose
`setOwner` has no access check, it fails with a report that names `setOwner(address)`, the half of
its statement that is not proved and the path on which it is not.
-/

namespace RatsolTest.VC

open Ratsol.Spec RatsolTest.Owner

-- one goal per function, in the order of the specification, each the function's statement
example : Meets interface ownerCode ownerSpec := by
  meets_goals
  case «setOwner(address)» => exact setOwnerAuto
  case «owner()» => exact ownerGetterAuto

-- the goal of `owner()`, as `meets_goals` states it
/--
trace: case «owner()»
⊢ ∀ (σ : EvmYul.Storage) (caller : EvmYul.AccountAddress) (value : EvmYul.UInt256),
    (¬↑value.toNat = 0 → Ratsol.Yul.callReverted (call ownerCode σ caller value 2376452955 []) = true) ∧
      (¬¬↑value.toNat = 0 →
        ∃ σ',
          Ratsol.Yul.storageAfter (call ownerCode σ caller value 2376452955 []) = some σ' ∧
            ∃ res < 2 ^ 160,
              Ratsol.Yul.returnData (call ownerCode σ caller value 2376452955 []) =
                  some (EvmYul.UInt256.ofNat res).toByteArray ∧
                ↑res = ↑({ slot := 0, offset := 0, size := 20 }.get (slotWord σ' (EvmYul.UInt256.ofNat 0))) ∧
                  ↑({ slot := 0, offset := 0, size := 20 }.get (slotWord σ' (EvmYul.UInt256.ofNat 0))) =
                    ↑({ slot := 0, offset := 0, size := 20 }.get (slotWord σ (EvmYul.UInt256.ofNat 0))))
-/
#guard_msgs in
example : Meets interface ownerCode ownerSpec := by
  meets_goals
  case «setOwner(address)» => exact setOwnerAuto
  trace_state
  exact ownerGetterAuto

/--
error: the specification does not check against the interface: line 1, column 6: this specification is for 'Other', but the contract is 'Owner'
-/
#guard_msgs in
example : Meets interface ownerCode "spec Other { }" := by
  meets_goals

/--
error: the specification does not check against the interface: line 1, column 6: the function owner() has no specification
-/
#guard_msgs in
example : Meets interface ownerCode
    "spec Owner { function setOwner(address a) { reverts_if msg.value != 0; } }" := by
  meets_goals

/--
error: the interface and the specification must not depend on local variables:
  checkText interface t
-/
#guard_msgs in
example (t : String) : Meets interface ownerCode t := by
  meets_goals

-- the other goals stay
example : Meets interface ownerCode ownerSpec ∧ True := by
  refine ⟨?_, ?_⟩
  meets_goals
  case «setOwner(address)» => exact setOwnerAuto
  case «owner()» => exact ownerGetterAuto
  trivial

/--
error: the goal is not `Meets interface code text`:
  True
-/
#guard_msgs in
example : True := by
  meets_goals

-- `vc_meets`: the whole specification
example : Meets interface ownerCode ownerSpec := by
  vc_meets

-- on the mutant it fails, and the report names the function, the half of its statement and the
-- path: a call with no value from a caller other than the owner does not revert
/--
error: vc_meets: could not prove that ownerBuggyCode meets the specification of Owner.

Each goal below is left open on one path through the code. Its hypotheses are the call (storage σ, caller, value, the arguments), the clause and the branch conditions on the path (vc_0, vc_1, …). `⊢ False` means that on this path the call does not do what the specification asks: if the hypotheses can all hold, they describe a counterexample.

setOwner(address): when reverts_if holds, the call must revert; 1 goal left open:
σ : EvmYul.Storage
caller : EvmYul.AccountAddress
value : ℕ
hvalue : value < 2 ^ 256
newOwner : ℕ
hnewOwner : newOwner < 2 ^ 160
hreverts_if : ¬↑value = 0 ∨ ¬↑↑caller = ↑(slotWord σ (EvmYul.UInt256.ofNat 0) % 2 ^ 160)
vc_0 : value = 0
⊢ False
-/
#guard_msgs in
example : Meets interface ownerBuggyCode ownerSpec := by
  vc_meets

end RatsolTest.VC
