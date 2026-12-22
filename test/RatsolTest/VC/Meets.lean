import RatsolTest.Owner.VC
import Ratsol.VC.Meets

/-!
# `meets_goals` tests

On Owner, `meets_goals` gives one goal per function, tagged with its signature and stated as the
specification's statement: the proofs of the statements written out in `Owner/Spec.lean` close them.
A specification that does not check, and a goal that is not `Meets`, are errors.

`vc_meets` itself is tested on the examples: `owner_meets` and the report on `OwnerBuggy` in
`Owner/VC.lean`. Here: when the proof of a function runs out of heartbeats, the report says so and
names the functions that were not tried.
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

-- out of heartbeats in `setOwner`: the report gives the timeout and names `owner()` as not tried
/--
setOwner(address): the proof stopped with an error:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20000 in
example : Meets interface ownerCode ownerSpec := by
  vc_meets

/--
Not tried, for lack of heartbeats (see `maxHeartbeats`): owner().
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20000 in
example : Meets interface ownerCode ownerSpec := by
  vc_meets

end RatsolTest.VC
