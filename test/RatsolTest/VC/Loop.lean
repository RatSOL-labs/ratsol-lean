import Ratsol.VC.Loop

/-!
# `vc_loop` tests on small goals

An `if` on an outcome whose condition the context does not decide is split on; one the context
decides is not; other goals are left as they were. `vc_leaf` takes a returned word as the witness of
the statement's `∃ res`, with or without an `ensures`, compares addresses by their numbers and
returned words by their values, splits on the `if`s in the hypotheses, and decides a goal with no
variable.
`leaves_goal` is used here to check that a proof ends without error and leaves a goal open.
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

-- a condition that the context decides but whose equation cannot be a rewrite rule from left to
-- right (`x = x % 7`): it is rewritten to `True`, and the loop takes the branch
example (x : Nat) (hx : x < 7) :
    (if x = x % 7 then (Except.ok 1 : Except Nat Nat) else Except.ok 2) = Except.ok 1 := by
  vc_loop

-- `solc`'s check that a `bool` argument is clean, `iszero(eq(f, iszero(iszero(f))))`: the word
-- compared with is chosen by `f = 0`, and the check passes for `f < 2`
example (f : Nat) (hf : f < 2) :
    (if ¬((EvmYul.UInt256.ofNat f).eq (EvmYul.UInt256.ofNat f).isZero.isZero).isZero
        = EvmYul.UInt256.ofNat 0
      then (Except.error 0 : Except Nat Nat) else Except.ok 1) = Except.ok 1 := by
  vc_loop

-- but not for any word
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ f : Nat,
      (if ¬((EvmYul.UInt256.ofNat f).eq (EvmYul.UInt256.ofNat f).isZero.isZero).isZero
          = EvmYul.UInt256.ofNat 0
        then (Except.error 0 : Except Nat Nat) else Except.ok 1) = Except.ok 1) by
    intro f
    vc_loop
  trivial

-- a conditional expression in a hypothesis, as a specification's `c ? a : b`: split into its cases
example (x c : Nat) (hx : x ≤ 5) (hc : c ≤ 5) (h : 10 < if x < c then x else c) : False := by
  vc_leaf

-- an `if` in a hypothesis whose case gives `¬w = w` closes that case: here `solc`'s check that a
-- `bool` argument is clean, failed, for an argument below 2
example (f : Nat) (hf : f < 2)
    (h : ¬(if f = 0 then (if f = 0 then EvmYul.UInt256.ofNat 0 else EvmYul.UInt256.ofNat 1)
      else if f = 1 then EvmYul.UInt256.ofNat 0 else EvmYul.UInt256.ofNat 1)
        = EvmYul.UInt256.ofNat 0) :
    False := by
  vc_leaf

-- the same check, passed, for an argument above 1: the case of the split where it passes compares
-- two different word literals
example (f : Nat) (hf : 2 ≤ f) (hf' : f < 2 ^ 256)
    (h : ¬¬(if f = 0 then (if f = 0 then EvmYul.UInt256.ofNat 0 else EvmYul.UInt256.ofNat 1)
      else if f = 1 then EvmYul.UInt256.ofNat 0 else EvmYul.UInt256.ofNat 1)
        = EvmYul.UInt256.ofNat 0) :
    False := by
  vc_leaf

-- a branch condition is not rewritten with a side condition that only follows from itself: here
-- `vc_0` says that `a + b` does not overflow, which contradicts `hreverts_if`
example (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (vc_0 : ¬(a + b) % 2 ^ 256 < a)
    (hreverts_if : 2 ^ 256 ≤ a + b) : False := by
  vc_leaf

-- a returned word: the witness of `∃ res` is the word itself
example (x : Nat) :
    ∃ res, res < 2 ^ 160 ∧ (EvmYul.UInt256.ofNat (x % 2 ^ 160)).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray ∧ (res : Int) = (x : Int) % 2 ^ 160 := by
  vc_leaf

-- a returned word with no `ensures`: only its bound is left
example (w : Nat) :
    ∃ res, res < 2 ^ 256 ∧ (EvmYul.UInt256.ofNat w).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray := by
  vc_leaf

-- and below a smaller bound, an address
example (x : Nat) :
    ∃ res, res < 2 ^ 160 ∧ (EvmYul.UInt256.ofNat (x % 2 ^ 160)).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray := by
  vc_leaf

-- the returned word and the one `ensures result == 0` fixes, compared by their values
example (x : Nat) (hx : ¬0 < x) :
    (EvmYul.UInt256.ofNat x).toByteArray = (EvmYul.UInt256.ofNat 0).toByteArray := by
  vc_leaf

-- not when the two can differ
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ x : Nat, x < 2 →
      (EvmYul.UInt256.ofNat x).toByteArray = (EvmYul.UInt256.ofNat 0).toByteArray) by
    intro x hx
    first | vc_leaf | skip
  trivial

-- `stop()` ends the call, in the state it is reached in
example (s : EvmYul.Yul.State) :
    EvmYul.Yul.exec 10 <s { stop() } > none s = .error (.YulHalt s ⟨0⟩) := by
  vc_simp []

-- a returned `bytes4`: the four bytes at the high end of the word, with zeros after them
example (w : Nat) :
    ∃ res, res < 2 ^ 32 ∧ (EvmYul.UInt256.ofNat (w % 2 ^ 32 * 2 ^ 224)).toByteArray
      = (EvmYul.UInt256.ofNat (2 ^ 224 * res)).toByteArray ∧ (res : Int) = (w : Int) % 2 ^ 32 := by
  vc_leaf

example (w : Nat) :
    ∃ res, res < 2 ^ 32 ∧ (EvmYul.UInt256.ofNat (w % 2 ^ 32 * 2 ^ 224)).toByteArray
      = (EvmYul.UInt256.ofNat (2 ^ 224 * res)).toByteArray := by
  vc_leaf

-- not when the bytes after the four can be other than 0
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ w : Nat, ∃ res, res < 2 ^ 32 ∧ (EvmYul.UInt256.ofNat w).toByteArray
      = (EvmYul.UInt256.ofNat (2 ^ 224 * res)).toByteArray) by
    intro w
    first | vc_leaf | skip
  trivial

-- a returned bool: the word is 0, and the statement says that it is 0 exactly when the stored byte
-- is (`¬0 = 0 ↔ …` becomes `¬True ↔ …` on the way)
example (w : Nat) (hw : w / 1461501637330902918203684832716283019655932542976 % 256 = 0) :
    ∃ res, res < 2 ∧ (EvmYul.UInt256.ofNat 0).toByteArray = (EvmYul.UInt256.ofNat res).toByteArray ∧
      (¬res = 0 ↔ ¬(w : Int) / 1461501637330902918203684832716283019655932542976 % 256 = 0) := by
  vc_leaf

-- a returned `int24`: the word is the sign extension of a field, with or without an `ensures`
example (w : Nat) :
    ∃ res, res < 2 ^ 24 ∧ (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend 24 (w % 2 ^ 24))).toByteArray
        = (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend 24 res)).toByteArray ∧
      Ratsol.Math.signedValue 24 res = Ratsol.Math.signedValue 24 (w % 2 ^ 24) := by
  vc_leaf
example (w : Nat) :
    ∃ res, res < 2 ^ 24 ∧ (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend 24 (w % 2 ^ 24))).toByteArray
        = (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend 24 res)).toByteArray := by
  vc_leaf

-- a constant returned: there is no variable in the goal, but a value to give
example : ∃ res, res < 2 ^ 8 ∧ (EvmYul.UInt256.ofNat 18).toByteArray
    = (EvmYul.UInt256.ofNat res).toByteArray ∧ (res : Int) = 18 := by
  vc_leaf
example : ∃ res, res < 2 ^ 8 ∧ (EvmYul.UInt256.ofNat (2 ^ 256 - 128)).toByteArray
    = (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend 8 res)).toByteArray ∧
      Ratsol.Math.signedValue 8 res = -128 := by
  vc_leaf

-- not the field itself, whose bits above the 24 are 0 when it is negative
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ w : Nat, ∃ res, res < 2 ^ 24 ∧ (EvmYul.UInt256.ofNat (w % 2 ^ 24)).toByteArray
      = (EvmYul.UInt256.ofNat (Ratsol.Abi.signExtend 24 res)).toByteArray) by
    intro w
    first | vc_leaf | skip
  trivial

-- a condition that is an implication, as that of a checked signed sum becomes, is decided once
example (a b : Int) (h : a ≤ 5 → b < 0) :
    (if a ≤ 5 → b < 0 then (Except.ok 1 : Except Nat Nat) else Except.ok 2) = Except.ok 1 := by
  vc_loop

-- not when the word can be above the bound
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ x : Nat, ∃ res, res < 2 ^ 160 ∧ (EvmYul.UInt256.ofNat x).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray ∧ (res : Int) = x) by
    intro x
    first | vc_leaf | skip
  trivial

-- nor with no `ensures`
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ x : Nat, ∃ res, res < 2 ^ 160 ∧ (EvmYul.UInt256.ofNat x).toByteArray
      = (EvmYul.UInt256.ofNat res).toByteArray) by
    intro x
    first | vc_leaf | skip
  trivial

-- an address stored in a slot, read as an address (`AccountAddress.ofUInt256`) and returned as a
-- word: its low 160 bits, the word the getter returns
example (w : Nat) :
    (EvmYul.UInt256.ofNat (w % 2 ^ 160)).toByteArray = (EvmYul.UInt256.ofNat
      (EvmYul.AccountAddress.ofUInt256 (.ofNat (w % 2 ^ 160))).val).toByteArray := by
  vc_loop

-- addresses are compared by their numbers: a caller other than the owner stored in a word is not
-- that word's low 160 bits
example (c : EvmYul.AccountAddress) (w : Nat) (hw : w < 2 ^ 256)
    (h : c ≠ EvmYul.AccountAddress.ofUInt256 ((EvmYul.UInt256.ofNat w).land
      (EvmYul.UInt256.ofNat 0xffffffffffffffffffffffffffffffffffffffff)))
    (vc_0 : c.val = w % 2 ^ 160) : False := by
  vc_leaf

-- and an owner written over the upper bits of a word is the address written
example (h n : Nat) (hn : n < 2 ^ 160) :
    EvmYul.AccountAddress.ofUInt256 (.ofNat ((h * 2 ^ 160) % 2 ^ 256 ||| n))
      = EvmYul.AccountAddress.ofUInt256 (.ofNat n) := by
  vc_leaf

-- a goal with no variable left, such as revert data compared with the bytes a statement expects,
-- is decided
example : Ratsol.Abi.panicData 17 = Ratsol.Abi.panicData Ratsol.Abi.panicOverflow := by
  vc_leaf

-- `vc_decide` does not try a goal that mentions a variable
example : True := by
  fail_if_success have : ∀ x : Nat, x + 0 = x := fun x => by vc_decide
  trivial

/-- `solc`'s check that the product of `x` and `y` fits in a word: 0 if it does. -/
def productCheck (x y : EvmYul.UInt256) : EvmYul.UInt256 := (x.isZero.lor (y.eq ((x.mul y).div x))).isZero

example (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h : x * y < 2 ^ 256) :
    productCheck (.ofNat x) (.ofNat y) = .ofNat 0 := by unfold productCheck; vc_loop
example (x y : Nat) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h : 2 ^ 256 ≤ x * y) :
    productCheck (.ofNat x) (.ofNat y) = .ofNat 1 := by unfold productCheck; vc_loop

example (σ : EvmYul.Storage) (x : Nat) (hx : x < 2 ^ 256)
    (h : x * Ratsol.Spec.slotWord σ (.ofNat 0) < 2 ^ 256) :
    productCheck (.ofNat x) (.ofNat (Ratsol.Spec.slotWord σ (.ofNat 0))) = .ofNat 0 := by
  unfold productCheck; vc_loop

-- nothing is known of the factors: not decided
example (x y : Nat) :
    productCheck (.ofNat x) (.ofNat y) = .ofNat 0 ∨ True := by
  fail_if_success (left; unfold productCheck; vc_loop; done)
  right; trivial

-- the first line of `log2` on its own, which other code may compute too, stays an `if`
example (x : Nat) (hx : x < 2 ^ 256) (h : 2 ^ 128 ≤ x) :
    ((EvmYul.UInt256.ofNat x).gt (.ofNat (2 ^ 128 - 1))).shiftLeft (.ofNat 7) = .ofNat 128 := by
  vc_loop

-- `m[a][b]` and `m[b][a]` are the same entry when `a = b ∧ b = a`, whose parts would rewrite each other
-- for ever: such a hypothesis rewrites only itself
set_option linter.unusedTactic false in
open Lean Elab Tactic in
example (a b c : Nat) (_h : a = b ∧ b = a) (_h' : a = b ∧ b = c) : True := by
  run_tac withMainContext do
    let uses := (← Ratsol.VC.simpHyps).map (·.2)
    unless uses == #[.itself, .asIs, .asIs] do throwError "{repr uses}"
  trivial

-- an equation with a literal on the left only is used from right to left, on numbers, words and
-- integers, and one between two literals or with the literal on the right as it is
set_option linter.unusedTactic false in
open Lean Elab Tactic in
example (c : Nat) (i : Int) (w : EvmYul.UInt256) (_h₁ : 0 = c % 256) (_h₂ : .ofNat 0 = w)
    (_h₃ : -1 = i) (_h₄ : c % 256 = 0) (_h₅ : 0 = 1) : True := by
  run_tac withMainContext do
    let uses := (← Ratsol.VC.simpHyps).map (·.2)
    unless uses == #[.reversed, .reversed, .reversed, .asIs, .asIs] do throwError "{repr uses}"
  trivial

-- such an equation replaces the term, not the literals of the goal
example (c : Nat) (P : Nat → Nat → Prop) (_h : 0 = c % 256) (_h0 : P 0 0) : P 0 (c % 256) := by
  run_tac Ratsol.VC.runVcSimp

-- so does each part of a conjunction
example (a b : Nat) (P : Nat → Prop) (_h : 0 = a % 256 ∧ b % 256 = 1 ∧ 0 = b % 7) (_h0 : P 0) :
    P 0 ∧ P (a % 256) ∧ P (b % 7) := by
  run_tac Ratsol.VC.runVcSimp

-- a hypothesis shadowed by a later one of the same name is not used
set_option linter.unusedVariables false in
example (c : Nat) (P : Nat → Prop) (h : 0 = c) (_h0 : P 5) : c < 7 → P 5 := by
  intro h
  run_tac Ratsol.VC.runVcSimp

end RatsolTest.VC
