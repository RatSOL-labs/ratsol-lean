import RatsolTest.Token.Spec
import Ratsol.VC.Meets
import Ratsol.Axioms
import RatsolTest.VC.Loop

/-!
# Token example: the specification by symbolic execution

`tokenCode` meets `Token.spec` by `vc_meets` alone (`token_meets`), invariant included: every call
that does not revert keeps the balances adding up to `totalSupply`. In `transfer`, the receiver's
balance is read after the caller's is written: the collision freedom hypothesis
(`hinj : MappingSlotsInjective 2`) turns the comparison of the two slots into a comparison of the
addresses, and the proof splits on whether the receiver is the caller.

Control: on `TokenBuggy`, which reads both balances before writing either, `vc_meets` fails on
`transfer`, on paths of a transfer to oneself: the balance grows by the amount, or the call reverts
when that addition would overflow. `vc_prove`, which proves `transferToSelfKeeps` for `tokenCode`,
leaves goals open for the same statement about `TokenBuggy`.
-/

namespace RatsolTest.Token

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout Ratsol.Spec

set_option maxHeartbeats 4000000 in
/-- `tokenCode` meets `Token.spec`, given collision freedom for its slots. -/
theorem token_meets : Meets interface tokenCode tokenSpec := by
  vc_meets

#assert_proved token_meets

/--
transfer(address,uint256): when reverts_if does not hold, the call must end normally, return a value of type bool and ensures and the invariant must hold; 2 goals left open:
-/
#guard_msgs (substring := true) in
set_option maxHeartbeats 4000000 in
example : Meets interface tokenBuggyCode tokenSpec := by
  vc_meets

-- `transferToSelfKeeps`'s statement about storage does not hold for the mutant, and `vc_prove` leaves
-- the paths on which the balance changes open
set_option maxHeartbeats 4000000 in
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ (σ : Storage) (caller : AccountAddress) (amt : Nat), amt < 2 ^ 256 →
      amt ≤ (balanceOf σ caller).toNat →
      slotAfter (balSlot caller) (callDispatcher 100 .none
        (txStateWith tokenBuggyCode σ caller ⟨0⟩ (calldataOf selTransfer [caller.val, amt])))
        = some (balanceOf σ caller)) by
    vc_prove
  trivial

end RatsolTest.Token
