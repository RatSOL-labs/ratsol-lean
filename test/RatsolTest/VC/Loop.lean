import Ratsol.VC.Loop

/-!
# `vc_loop` tests on small goals

An `if` on an outcome whose condition the context does not decide is split on; one the context
decides is not; other goals are left as they were. `vc_leaf` takes a returned word as the witness of
the statement's `∃ res`. `leaves_goal` is used here and in the examples' tests to check that a proof
ends without error and leaves a goal open.
-/

namespace RatsolTest.VC

open Lean Meta Elab Tactic in
/-- `leaves_goal stmt by tac`: `tac` runs on a new goal `stmt` without error and leaves a goal open.
    The state is restored afterwards, so nothing about `stmt` is proved. -/
elab "leaves_goal " stmt:term " by " tac:tacticSeq : tactic => do
  let s ← saveState
  let ty ← Term.elabTermAndSynthesize stmt (some (.sort .zero))
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  setGoals [m.mvarId!]
  evalTactic tac
  let left := (← getGoals).length
  s.restore
  if left == 0 then throwError "leaves_goal: the tactic closed the goal"

-- split on `x = 0`, then each branch closes
example (x : Nat) :
    (if x = 0 then (Except.ok 1 : Except Nat Nat) else Except.ok 1) = Except.ok 1 := by
  vc_loop

-- decided by a hypothesis, through arithmetic
example (x : Nat) (hx : 5 < x) :
    (if x < 3 then (Except.error 0 : Except Nat Nat) else Except.ok 1) = Except.ok 1 := by
  vc_loop

-- the other goals stay: `vc_loop` works on the main goal only
example (x : Nat) :
    ((if x = 0 then (Except.ok 1 : Except Nat Nat) else Except.ok 1) = Except.ok 1) ∧ 2 = 2 := by
  refine ⟨?_, ?_⟩
  · vc_loop
  rfl

example (x : Nat) :
    ((if x = 0 then (Except.ok 1 : Except Nat Nat) else Except.ok 1) = Except.ok 1) ∧ 2 = 2 := by
  refine ⟨?_, ?_⟩
  vc_loop
  rfl

-- with no hypotheses at all (`vc_simp []`)
example : (if 1 = 1 then (Except.ok 1 : Except Nat Nat) else Except.ok 2) = Except.ok 1 := by
  vc_loop

-- a false goal stays open, and the loop ends without error
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ x : Nat, (if x = 0 then (Except.ok 1 : Except Nat Nat) else Except.ok 2) = Except.ok 1) by
    intro x
    vc_loop
  trivial

-- a returned word: the witness of `∃ res` is the word itself
example (x : Nat) :
    ∃ res, res < 2 ^ 160 ∧ (EvmYul.UInt256.ofNat (x % 2 ^ 160)).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray ∧ (res : Int) = (x : Int) % 2 ^ 160 := by
  vc_leaf

-- not when the word can be above the bound
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ x : Nat, ∃ res, res < 2 ^ 160 ∧ (EvmYul.UInt256.ofNat x).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray ∧ (res : Int) = x) by
    intro x
    first | vc_leaf | skip
  trivial

end RatsolTest.VC
