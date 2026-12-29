import RatsolTest.VC.Loop

/-!
# `vc_sum_facts` tests

On storage after writes, for a mapping at slot 0 and a static slot 1 under `MappingSlotsInjective 2`:
the facts `vc_sum_facts` adds, one per write, with the sums as variables; a transfer between two
addresses keeps the sum, by `vc_leaf`; writes to entries of two mappings change the sum of each; and
a write to a slot the lemmas do not cover gives no fact, so the sum after it is left unrelated and the
goal open.
-/

namespace RatsolTest.VC.Sum

open EvmYul Ratsol.Layout Ratsol.Spec Ratsol.Ghost

/-- The entry of address `a` in the mapping at slot 0. -/
local notation "slot " a:max => mappingSlot (UInt256.ofNat 0) (UInt256.ofNat a)

-- a write to an entry and a write to the static slot: one fact each, from the last write down
/--
trace: hinj : MappingSlotsInjective 2
acc : Account OperationType.Yul
a v : ℕ
ha : a < 2 ^ 160
sum_0 sum_1 sum_2 : ℕ
hsum_0 : sum_0 = sum_1
hsum_1 : ↑sum_1 = ↑sum_2 - ↑(slotWord acc.storage (slot a)) + ↑(UInt256.ofNat v).toNat
⊢ ↑sum_0 = ↑sum_2 - ↑(slotWord acc.storage (slot a)) + ↑(UInt256.ofNat v).toNat
-/
#guard_msgs in
example (hinj : MappingSlotsInjective 2) (acc : Account .Yul) (a v : Nat) (ha : a < 2 ^ 160) :
    (mappingSum (slotWord ((acc.updateStorage (slot a) (.ofNat v)).updateStorage
      (.ofNat 1) (.ofNat 5)).storage) 0 : Int)
      = mappingSum (slotWord acc.storage) 0 - slotWord acc.storage (slot a) + (UInt256.ofNat v).toNat := by
  vc_sum_facts
  trace_state
  omega

-- a transfer of `amt` from `a` to `b ≠ a` keeps the sum
example (hinj : MappingSlotsInjective 2) (acc : Account .Yul) (a b amt : Nat) (ha : a < 2 ^ 160)
    (hb : b < 2 ^ 160) (hab : a ≠ b) (henough : amt ≤ slotWord acc.storage (slot a))
    (hfit : slotWord acc.storage (slot b) + amt < 2 ^ 256) :
    mappingSum (slotWord ((acc.updateStorage (slot a)
        (.ofNat (slotWord acc.storage (slot a) - amt))).updateStorage (slot b)
        (.ofNat (slotWord acc.storage (slot b) + amt))).storage) 0
      = mappingSum (slotWord acc.storage) 0 := by
  vc_leaf

-- an entry of one mapping, then one of another at slot 1: the second reads its old value past the
-- first write
example (hinj : MappingSlotsInjective 2) (acc : Account .Yul) (a b v : Nat) (ha : a < 2 ^ 160)
    (hb : b < 2 ^ 160) (hv : v < 2 ^ 256)
    (hz : slotWord acc.storage (mappingSlot (.ofNat 1) (.ofNat b)) = 0) :
    mappingSum (slotWord ((acc.updateStorage (slot a) (.ofNat v)).updateStorage
      (mappingSlot (.ofNat 1) (.ofNat b)) (.ofNat v)).storage) 1
      = mappingSum (slotWord acc.storage) 1 + v := by
  vc_leaf

-- a write to the second slot of a struct in the mapping at slot 1 leaves the sum of the one at slot 0
example (hinj : MappingSlotsInjective 2) (hmembers : MemberSlotsInjective 2 2) (acc : Account .Yul)
    (a : Nat) (ha : a < 2 ^ 160) (v : UInt256) :
    mappingSum (slotWord (acc.updateStorage (memberSlot (.ofNat 1) (.ofNat a) 1) v).storage) 0
      = mappingSum (slotWord acc.storage) 0 := by
  vc_leaf

-- a write to a slot that is neither a static slot below 2 nor an address-keyed entry: no fact, and
-- the sum after it is unrelated to the sum before
set_option linter.unusedTactic false in
example : True := by
  leaves_goal (∀ (hinj : MappingSlotsInjective 2) (acc : Account .Yul) (k : UInt256),
      mappingSum (slotWord (acc.updateStorage k (.ofNat 0)).storage) 0
        = mappingSum (slotWord acc.storage) 0) by
    intro hinj acc k
    try vc_leaf
  trivial

end RatsolTest.VC.Sum
