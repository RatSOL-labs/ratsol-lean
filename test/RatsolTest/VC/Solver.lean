import Ratsol.VC.Solver
import Ratsol.Axioms

/-!
# `vc_solver` tests

`vc_solver` closes goals that `vc_loop` leaves open by asking cvc5 through lean-smt, whose proof is
rebuilt in Lean and checked by the kernel. Here:

- goals in the form `vc_meets` leaves them: a product of storage words, a mapping entry under the
  collision freedom hypothesis with addresses as keys, and the words of two such entries;
- goals it does not close, each with its reason: a false goal (a model), and two goals whose proof
  lean-smt rebuilds wrongly, which the kernel rejects before the tactic closes anything.

Lake loads cvc5's library (`lean-cvc5`) for the modules that import `Ratsol.VC.Solver`; `lean` run by
hand needs `--load-dynlib` with it.
-/

namespace RatsolTest.VC.Solver

open EvmYul Ratsol.Spec Ratsol.Layout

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
