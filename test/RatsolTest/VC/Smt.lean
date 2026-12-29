import Ratsol.VC.Smt
import Ratsol.Layout.NestedMapping

/-!
# Open goals as SMT queries

`smt_query` logs the query `vc_meets` reports for an open goal. These goals are small stand-ins for
the ones it leaves open: each query is checked against the expected script, which a solver reads.
-/

namespace RatsolTest.VC.Smt

open EvmYul Ratsol.Spec Ratsol.Layout

-- the call's values come first, with their bounds; a hypothesis is asserted, the conclusion negated
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v1 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v2 1461501637330902918203684832716283019655932542976))
(assert (= v3 (sw 0)))
(assert (not (= v0 (mod v3 1461501637330902918203684832716283019655932542976))))
(assert (not (=> (= v1 0) false)))
(check-sat)
(get-value (v0 v1 v2 v3))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) (hvalue : value < 2 ^ 256)
    (newOwner : Nat) (hnewOwner : newOwner < 2 ^ 160)
    (h : ¬(caller.val : Int) = ((slotWord σ (UInt256.ofNat 0) % 2 ^ 160 : Nat) : Int)) : value = 0 → False := by
  smt_query newOwner
  intro hv
  sorry

-- a mapping's entries: their slots are injective, the returned word is the only candidate for the
-- `∃`, and the `forall` of the conclusion gets a witness
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-fun ms (Int Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v4 Int)
(assert (>= v4 0))
(assert (< v4 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v5 Int)
(assert (>= v5 0))
(assert (< v5 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v6 Int)
(assert (>= v6 0))
(declare-const v7 Int)
(assert (>= v7 0))
(assert (< v7 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v8 Int)
(assert (>= v8 0))
(assert (< v8 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v9 Int)
(assert (>= v9 0))
(assert (< v9 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (= v3 (ms 0 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v4 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v5 (sw v3)))
(assert (< v5 v2))
(assert (= v7 (ms 0 (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v8 (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v9 (sw v7)))
(assert (not (and (< 1 2) (and (=> (< v6 1461501637330902918203684832716283019655932542976) (=> (not (= v6 v0)) (= v9 0))) (not (= 1 0))))))
(assert (=> (and (< 0 1) (< (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v3 1)))
(assert (=> (and (and (< 0 1) (< (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (and (< 0 1) (< (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (= v3 v7)) (and (= 0 0) (= (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936)))))
(assert (=> (and (< 0 1) (< (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v7 1)))
(check-sat)
(get-value (v0 v1 v2 v4 v5 v8 v9 v6))
-/
#guard_msgs (info, drop warning) in
example (hinj : MappingSlotsInjective 1) (σ : Storage) (caller : AccountAddress) (value : Nat)
    (amount : Nat) (h : slotWord σ (mappingSlot (.ofNat 0) (.ofNat caller.val)) < amount) :
    ∃ res < 2, (UInt256.ofNat 1).toByteArray = (UInt256.ofNat res).toByteArray ∧
      (∀ x < 2 ^ 160, ¬x = caller.val →
        slotWord σ (mappingSlot (.ofNat 0) (.ofNat x)) = 0) ∧ ¬res = 0 := by
  smt_query amount
  sorry

-- the entries of a mapping inside a mapping: their slots collide with no slot the goal mentions
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-fun ms (Int Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v4 Int)
(assert (>= v4 0))
(assert (< v4 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v5 Int)
(assert (>= v5 0))
(assert (< v5 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v6 Int)
(assert (>= v6 0))
(declare-const v7 Int)
(assert (>= v7 0))
(assert (< v7 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v8 Int)
(assert (>= v8 0))
(assert (< v8 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v9 Int)
(assert (>= v9 0))
(assert (< v9 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v10 Int)
(assert (>= v10 0))
(assert (< v10 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v11 Int)
(assert (>= v11 0))
(assert (< v11 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert true)
(assert (= v3 (ms 0 (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v4 (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v5 (sw v3)))
(assert (= v5 0))
(assert (= v7 (ms 1 (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v8 (ms v7 (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v9 (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v10 (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v11 (sw v8)))
(assert (not (=> (< v6 1461501637330902918203684832716283019655932542976) (=> true (= v11 0)))))
(assert (=> (and (< 0 2) (< (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v3 2)))
(assert (=> (and (and (< 0 2) (< (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (and (< 1 2) (< (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (= v3 v7)) (and (= 0 1) (= (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936)))))
(assert (=> (= v3 v8) (and (= 0 v7) (= (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936)))))
(assert (=> (and (< 1 2) (< (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v7 2)))
(assert (=> (= v7 v8) (and (= 1 v7) (= (mod v6 115792089237316195423570985008687907853269984665640564039457584007913129639936) (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936)))))
(assert (>= v8 2))
(check-sat)
(get-value (v0 v1 v2 v4 v5 v9 v10 v11 v6))
-/
#guard_msgs (info, drop warning) in
example (hinj : MappingSlotsInjective 2) (σ : Storage) (caller : AccountAddress) (value spender : Nat)
    (hslots : NestedSlotApart 2 1 caller.val spender)
    (h : slotWord σ (mappingSlot (.ofNat 0) (.ofNat spender)) = 0) :
    ∀ x < 2 ^ 160, NestedSlotsDistinct 1 x spender 1 caller.val spender →
      slotWord σ (mappingSlot (mappingSlot (.ofNat 1) (.ofNat x)) (.ofNat spender)) = 0 := by
  smt_query spender
  sorry

-- members of structs of two slots: each is at its position after the slot of its entry, and the entries of
-- two keys are two slots apart
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-fun ms (Int Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(assert (< v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v4 Int)
(assert (>= v4 0))
(assert (< v4 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v5 Int)
(assert (>= v5 0))
(assert (< v5 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v6 Int)
(assert (>= v6 0))
(assert (< v6 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v7 Int)
(assert (>= v7 0))
(assert (< v7 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v1 1461501637330902918203684832716283019655932542976))
(assert (= v2 (ms 0 (mod v1 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v3 (mod v1 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v4 (sw (+ v2 1))))
(assert (= v4 1))
(assert (= v5 (ms 0 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v6 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v7 (sw v5)))
(assert (not (= v7 0)))
(assert (=> (and (< 0 1) (< (mod v1 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v2 1)))
(assert (<= (+ v2 2) 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (=> (and (and (< 0 1) (< (mod v1 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (and (< 0 1) (< (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (and (< v2 (+ v5 2)) (< v5 (+ v2 2)))) (and (= 0 0) (= (mod v1 115792089237316195423570985008687907853269984665640564039457584007913129639936) (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936)))))
(assert (=> (and (< 0 1) (< (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v5 1)))
(assert (<= (+ v5 2) 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(check-sat)
(get-value (v0 v1 v3 v4 v6 v7))
-/
#guard_msgs (info, drop warning) in
example (hinj : MappingSlotsInjective 1) (hmembers : MemberSlotsInjective 1 2) (σ : Storage)
    (caller : AccountAddress) (user : Nat) (hu : user < 2 ^ 160)
    (h : slotWord σ (memberSlot (.ofNat 0) (.ofNat user) 1) = 1) :
    slotWord σ (mappingSlot (.ofNat 0) (.ofNat caller.val)) = 0 := by
  smt_query user
  sorry

-- a returned word whose equation is next to that of another result, in brackets of their own
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (not (and (< (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 10) (and (= v2 v3) (= (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 3)))))
(check-sat)
(get-value (v0 v1 v2 v3))
-/
#guard_msgs (info, drop warning) in
example (caller : AccountAddress) (value a b : Nat) :
    ∃ x < 10, ((UInt256.ofNat a).toByteArray = (UInt256.ofNat x).toByteArray ∧ a = b) ∧ x = 3 := by
  smt_query a b
  sorry

-- a root is the number whose square is the last one up to its argument
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (<= (* v3 v3) v2))
(assert (< v2 (* (+ v3 1) (+ v3 1))))
(assert (not (= (+ v3 v3) 3)))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (caller : AccountAddress) (value a : Nat) : a.sqrt + a.sqrt = 3 := by
  smt_query a
  sorry

-- a logarithm is known by powers of two, which the solver has as `int.pow2`; other powers are unknown
-- numbers, and so is one with an exponent too large to compute with
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(declare-const v4 Int)
(assert (>= v4 0))
(declare-const v5 Int)
(assert (>= v5 0))
(declare-const v6 Int)
(assert (>= v6 0))
(declare-const v7 Int)
(assert (>= v7 0))
(assert (=> (< v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) (< v3 256)))
(assert (=> (= v2 0) (= v3 0)))
(assert (=> (and (> v2 0) (< v3 4096)) (and (<= (int.pow2 (mod v3 4096)) v2) (< v2 (* 2 (int.pow2 (mod v3 4096)))))))
(assert (< (ite (< (ite (>= v3 0) v3 0) 4096) (int.pow2 (mod (ite (>= v3 0) v3 0) 4096)) v4) v2))
(assert (= (+ (+ v5 (ite (< 1000000000 4096) (int.pow2 (mod 1000000000 4096)) v6)) (ite (< (* 2 v2) 4096) (int.pow2 (mod (* 2 v2) 4096)) v7)) 1))
(assert (not (= v2 256)))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (caller : AccountAddress) (value a : Nat) (h : (2 : Int) ^ (a.log2 : Int).toNat < a)
    (h' : 10 ^ a + 2 ^ (10 ^ 9) + 4 ^ a = 1) : a = 2 ^ 8 := by
  smt_query a
  sorry

-- arithmetic as Lean computes it: truncated `-`, `/` and `%` by a zero divisor, a mask, shifts;
-- a hypothesis with a quantifier constrains nothing, and an `∃` in a negative place gets a witness
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(declare-const v4 Bool)
(declare-const v5 Int)
(assert (>= v5 0))
(assert v4)
(assert (not (or (not (= v5 (ite (>= v2 v3) (- v2 v3) 0))) (= (+ (ite (= v3 0) 0 (div v2 v3)) (ite (= v3 0) v2 (mod v2 v3))) (+ (+ (mod v2 256) (div v2 8)) (* v2 4))))))
(check-sat)
(get-value (v0 v1 v2 v3 v5))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) (a b : Nat) (h : ∀ y : Nat, y < a) :
    ¬(∃ w : Nat, w = a - b) ∨ a / b + a % b = (a &&& 255) + (a >>> 3) + (a <<< 2) := by
  smt_query a b
  sorry

-- the returned word of a function with no `ensures`: only its bound is left to break
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(assert (< v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (= v2 (sw 1)))
(assert (not (and (< (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 256) true)))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) :
    ∃ res, res < 2 ^ 8 ∧ (UInt256.ofNat (slotWord σ (UInt256.ofNat 1))).toByteArray
      = (UInt256.ofNat res).toByteArray := by
  smt_query
  sorry

-- the bytes of the returned word against those of a literal, which `ensures result == 0` leaves
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (not (= (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 0)))
(check-sat)
(get-value (v0))
-/
#guard_msgs (info, drop warning) in
example (x : Nat) (hx : x < 2 ^ 256) :
    (UInt256.ofNat x).toByteArray = (UInt256.ofNat 0).toByteArray := by
  smt_query x
  sorry

-- the returned word of a `bytes4`: the bytes after the four must be 0, and the value is the word
-- divided by `2 ^ 224`
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(assert (< v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v1 4294967296))
(assert (= v2 (sw 1)))
(assert (not (and (= (mod (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 26959946667150639794667015087019630673637144422540572481103610249216) 0) (< (div (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 26959946667150639794667015087019630673637144422540572481103610249216) 4294967296) (= (div (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 26959946667150639794667015087019630673637144422540572481103610249216) v1))))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (t : Nat) (ht : t < 2 ^ 32) :
    ∃ res, res < 2 ^ 32 ∧ (UInt256.ofNat (slotWord σ (UInt256.ofNat 1))).toByteArray
      = (UInt256.ofNat (2 ^ 224 * res)).toByteArray ∧ res = t := by
  smt_query t
  sorry

-- the returned word of an `int24`: it must be the sign extension of its low 24 bits, whose signed
-- value is compared with that of the argument
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(assert (< v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v1 16777216))
(assert (= v2 (sw 1)))
(assert (not (and (= (let ((x (mod (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 16777216))) (ite (< x 8388608) x (+ x 115792089237316195423570985008687907853269984665640564039457584007913112862720))) (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936)) (< (mod (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 16777216) 16777216) (= (let ((x (mod (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 16777216))) (ite (< x 8388608) x (+ x (- 16777216)))) (let ((x v1)) (ite (< x 8388608) x (+ x (- 16777216))))))))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (t : Nat) (ht : t < 2 ^ 24) :
    ∃ res, res < 2 ^ 24 ∧ (UInt256.ofNat (slotWord σ (UInt256.ofNat 1))).toByteArray
      = (UInt256.ofNat (Ratsol.Abi.signExtend 24 res)).toByteArray ∧
        Ratsol.Math.signedValue 24 res = Ratsol.Math.signedValue 24 t := by
  smt_query t
  sorry

-- an `∃` that is not the one of a returned word is unknown
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Bool)
(assert (not v3))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) (a : Nat) :
    ∃ res < 2, (UInt256.ofNat 1).toByteArray = (UInt256.ofNat a).toByteArray ∧ res = 0 := by
  smt_query a
  sorry

-- a packed field: `|||` of disjoint bit ranges is a sum, so this query has no model
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v2 340282366920938463463374607431768211456))
(assert (= v3 (sw 0)))
(assert (not (= (div (+ (mod v3 340282366920938463463374607431768211456) (* v2 340282366920938463463374607431768211456)) 340282366920938463463374607431768211456) v2)))
(check-sat)
(get-value (v0 v1 v2 v3))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) (x : Nat) (hx : x < 2 ^ 128) :
    (slotWord σ (.ofNat 0) % 2 ^ 128 ||| x * 2 ^ 128) / 2 ^ 128 = x := by
  smt_query x
  sorry

-- a field between two others: `|||` with the word that has zeros there is a sum too
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v2 4294967296))
(assert (= v3 (sw 0)))
(assert (not (= (mod (div (+ (+ (* (div v3 20282409603651670423947251286016) 20282409603651670423947251286016) (mod v3 4722366482869645213696)) (* v2 4722366482869645213696)) 4722366482869645213696) 4294967296) v2)))
(check-sat)
(get-value (v0 v1 v2 v3))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) (x : Nat)
    (hx : x < 2 ^ 32) :
    (slotWord σ (.ofNat 0) / 2 ^ 104 * 2 ^ 104 + slotWord σ (.ofNat 0) % 2 ^ 72 ||| x * 2 ^ 72)
      / 2 ^ 72 % 2 ^ 32 = x := by
  smt_query x
  sorry

-- but not if the field is one bit too wide: then the result is unknown (`v3`)
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (not (= (mod (div v3 4722366482869645213696) 4294967296) (mod v2 4294967296))))
(check-sat)
(get-value (v0 v1 v2))
-/
#guard_msgs (info, drop warning) in
example (σ : Storage) (caller : AccountAddress) (value : Nat) (x : Nat) :
    (slotWord σ (.ofNat 0) / 2 ^ 104 * 2 ^ 104 + slotWord σ (.ofNat 0) % 2 ^ 72 |||
      x % 2 ^ 33 * 2 ^ 72) / 2 ^ 72 % 2 ^ 32 = x % 2 ^ 32 := by
  smt_query x
  sorry

-- an entry of a mapping inside a mapping: the read has both keys (`v5`, `v6`) and its word (`v7`)
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-fun ms (Int Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(assert (>= v3 0))
(assert (< v3 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v4 Int)
(assert (>= v4 0))
(assert (< v4 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v5 Int)
(assert (>= v5 0))
(assert (< v5 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v6 Int)
(assert (>= v6 0))
(assert (< v6 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v7 Int)
(assert (>= v7 0))
(assert (< v7 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (< v2 1461501637330902918203684832716283019655932542976))
(assert (= v3 (ms 0 (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v4 (ms v3 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v5 (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v6 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v7 (sw v4)))
(assert (not (= v7 0)))
(assert (not false))
(assert (=> (and (< 0 1) (< (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v3 1)))
(assert (=> (= v3 v4) (and (= 0 v3) (= (mod v2 115792089237316195423570985008687907853269984665640564039457584007913129639936) (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936)))))
(assert (>= v4 1))
(check-sat)
(get-value (v0 v1 v2 v5 v6 v7))
-/
#guard_msgs (info, drop warning) in
example (hinj : MappingSlotsInjective 1) (σ : Storage) (caller : AccountAddress) (value : Nat)
    (o : Nat) (ho : o < 2 ^ 160)
    (h : ¬slotWord σ (mappingSlot (mappingSlot (.ofNat 0) (.ofNat o)) (.ofNat caller.val)) = 0) :
    False := by
  smt_query o
  sorry

/-- The entry of `a` in the mapping at slot 0. -/
local notation "entryOf " a:max => mappingSlot (UInt256.ofNat 0) (UInt256.ofNat (Fin.val a))

-- a ghost variable and a sum over a mapping, before and after a write to an entry of it: the sum
-- before is at least the entry read, and the sum after adds what the write adds
/--
info: (set-logic ALL)
(set-option :produce-models true)
(declare-fun sw (Int) Int)
(declare-fun ms (Int Int) Int)
(declare-const v0 Int)
(assert (>= v0 0))
(assert (< v0 1461501637330902918203684832716283019655932542976))
(declare-const v1 Int)
(assert (>= v1 0))
(declare-const v2 Int)
(assert (>= v2 0))
(declare-const v3 Int)
(declare-const v4 Int)
(declare-const v5 Int)
(assert (>= v5 0))
(declare-const v6 Int)
(assert (>= v6 0))
(assert (< v6 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v7 Int)
(assert (>= v7 0))
(assert (< v7 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v8 Int)
(assert (>= v8 0))
(assert (< v8 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(declare-const v9 Int)
(assert (< v2 115792089237316195423570985008687907853269984665640564039457584007913129639936))
(assert (= (+ v5 v4) v3))
(assert (= v6 (ms 0 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936))))
(assert (= v7 (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936)))
(assert (= v8 (sw v6)))
(assert (<= v2 v8))
(assert (not (= (+ (+ v5 (ite (< (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976) (- (mod (ite (>= v8 v2) (- v8 v2) 0) 115792089237316195423570985008687907853269984665640564039457584007913129639936) v8) v9)) v4) v3)))
(assert (=> (and (< 0 1) (< (mod v0 115792089237316195423570985008687907853269984665640564039457584007913129639936) 1461501637330902918203684832716283019655932542976)) (>= v6 1)))
(assert (>= v5 (ite (< v7 1461501637330902918203684832716283019655932542976) v8 0)))
(check-sat)
(get-value (v0 v1 v2 v3 v4 v5 v7 v8))
-/
#guard_msgs (info, drop warning) in
open Ratsol.Ghost in
example (hinj : MappingSlotsInjective 1) (σ : Storage) (caller : AccountAddress) (value : Nat)
    (deposited withdrawn : Int) (amount : Nat) (hamount : amount < 2 ^ 256)
    (hinvariant : (mappingSum (slotWord σ) 0 : Int) + withdrawn = deposited)
    (h : amount ≤ slotWord σ (entryOf caller)) :
    (mappingSum (slotWord ({ (default : Account .Yul) with storage := σ }.updateStorage
        (entryOf caller) (.ofNat (slotWord σ (entryOf caller) - amount))).storage) 0 : Int)
      + withdrawn = deposited := by
  smt_query [deposited withdrawn] amount
  sorry

-- a query reads back from its JSON
open Ratsol.VC.Smt in
#guard
  let q : Query := Query.mk "(check-sat)\n" "v0" none [some "v1", none]
    [(.slot 2, "v2"), (.entry 0 ["v3"], "v4"), (.entry 1 ["v6", "v7"], "v8")] ["v5"]
    [some "v9", none] [(0, "v10")] (some "v11") none none []
  let deployed := { q with self := "v13", immutables := [(7, "v12")] }
  Query.fromJson? q.toJson == .ok q && Query.fromJson? deployed.toJson == .ok deployed

-- a mapping entry has a key
open Ratsol.VC.Smt in
#guard (Place.fromJson? (Lean.Json.mkObj [("mapping", 0), ("keys", Lean.Json.arr #[]),
  ("word", "v0")])).toOption.isNone

end RatsolTest.VC.Smt
