import RatsolTest.Tally.Code
import Ratsol

/-!
# Tally example: `add`

`add(x)` credits `min(x, cap)` to the caller's count and to the total. Its Yul calls two Yul
functions: `fun_min` (with an early `leave`) and, twice, `checked_add_uint256`, which panics with
code `0x11` on overflow. The theorems run `callDispatcher` on Tally's complete runtime Yul, with
symbolic storage `σ` (so every count, the total and the cap), caller and `x`, and fuel 100.

Storage: `counts[a]` at `countSlot a` (`mappingSlot 0 a`), `total` at slot 1, `cap` at slot 2.

- `addCredits`: when neither sum overflows, the call succeeds; the caller's count and the total
  both grow by `min x cap`. The total is read after the count is written, so the theorem needs the
  caller's slot to differ from slot 1 (`hne`); `MappingSlotsInjective 3` gives that.
- `addKeepsOtherSlots`: the same call leaves every other slot as it was (no assumption about
  keccak256); `addKeepsOtherCounts`: in particular every other user's count, assuming
  `MappingSlotsInjective 3`.
- `addCountOverflowReverts`, `addTotalOverflowReverts`: if the count or the total would overflow,
  the call reverts with `Panic(0x11)` as revert data. `checkedAddPanicBranch`: the function that
  checks is `solc`'s checked addition, whose panic block has code `0x11`.
- `addValueReverts`: `add` is not payable.

Control: `mutantAddExceedsCap` proves that in `TallyBuggy` (whose `_min` returns the larger value), an
addition above the cap credits all of `x`. So the cap in `addCredits` comes from `fun_min` in the code.

Every theorem that runs the code is proved by symbolic execution alone (`vc_prove`), which follows
the calls of the two Yul functions; `addKeepsOtherCounts` follows from `addKeepsOtherSlots`.
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- The word in slot `k` of `σ` (0 if absent). -/
@[vc_unfold] def slotOf (σ : Storage) (k : UInt256) : UInt256 := (σ.find? k).getD (.ofNat 0)

/-- The slot of `counts[a]`. -/
@[vc_unfold] def countSlot (a : AccountAddress) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a.val)

/-- Under collision freedom for Tally's three static slots, a count is never in slot 1, `total`. -/
theorem countSlot_ne_total (hinj : MappingSlotsInjective 3) (a : AccountAddress) :
    countSlot a ≠ .ofNat 1 :=
  hinj.ne_static (by decide) (by decide) a

/-- The hypothesis of the theorems below has a model, for Tally's three static slots. -/
example : ∃ f, SlotsInjective f 3 := slotsInjective_satisfiable 3 (by decide)

/-! ## An addition that fits -/

set_option maxHeartbeats 4000000 in
/-- `add(x)` credits `min x cap` to the caller's count and to the total. -/
theorem addCredits (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hne : countSlot caller ≠ .ofNat 1)
    (hc : (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256)
    (ht : (slotOf σ (.ofNat 1)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256) :
    let r := callDispatcher 100 .none (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selAdd [x]))
    slotAfter (countSlot caller) r
        = some (.ofNat ((slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat))
      ∧ slotAfter (.ofNat 1) r
        = some (.ofNat ((slotOf σ (.ofNat 1)).toNat + min x (slotOf σ (.ofNat 2)).toNat)) := by
  vc_prove

#assert_proved addCredits

set_option maxHeartbeats 4000000 in
/-- `add(x)` leaves every slot other than the caller's count and the total as it was. No assumption
about keccak256 is needed. -/
theorem addKeepsOtherSlots (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hne : countSlot caller ≠ .ofNat 1)
    (hc : (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256)
    (ht : (slotOf σ (.ofNat 1)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256)
    (j : UInt256) (hj1 : j ≠ countSlot caller) (hj2 : j ≠ .ofNat 1) :
    slotAfter j (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selAdd [x]))) = some (slotOf σ j) := by
  vc_prove

#assert_proved addKeepsOtherSlots

/-- `add(x)` leaves every other user's count as it was, assuming keccak256 gives different users
different slots, none of them a static slot. -/
theorem addKeepsOtherCounts (hinj : MappingSlotsInjective 3) (σ : Storage)
    (caller other : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hc : (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256)
    (ht : (slotOf σ (.ofNat 1)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256)
    (ho : other ≠ caller) :
    slotAfter (countSlot other) (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selAdd [x])))
      = some (slotOf σ (countSlot other)) :=
  addKeepsOtherSlots σ caller x hx (countSlot_ne_total hinj caller) hc ht _ (hinj.addr_ne (by decide) ho)
    (countSlot_ne_total hinj other)

#assert_proved addKeepsOtherCounts

/-! ## An addition that overflows -/

set_option maxHeartbeats 4000000 in
/-- If the caller's count would overflow, `add(x)` reverts with `Panic(0x11)`. -/
theorem addCountOverflowReverts (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hc : 2 ^ 256 ≤ (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat) :
    revertData (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selAdd [x])))
      = some (panicData panicOverflow) := by
  vc_prove

#assert_proved addCountOverflowReverts

set_option maxHeartbeats 4000000 in
/-- If the count fits but the total would overflow, `add(x)` reverts with `Panic(0x11)`: the first
write is undone with the rest of the call. -/
theorem addTotalOverflowReverts (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hne : countSlot caller ≠ .ofNat 1)
    (hc : (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat < 2 ^ 256)
    (ht : 2 ^ 256 ≤ (slotOf σ (.ofNat 1)).toNat + min x (slotOf σ (.ofNat 2)).toNat) :
    revertData (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selAdd [x])))
      = some (panicData panicOverflow) := by
  vc_prove

#assert_proved addTotalOverflowReverts

/-- `add` is not payable: any `msg.value ≠ 0` reverts. -/
theorem addValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tallyCode σ caller value (calldataOf selAdd [x]))) = true := by
  vc_prove

#assert_proved addValueReverts

/-- The function both additions call is `solc`'s checked addition: `sum := add(x, y)`, then its panic
block with code `0x11` if `gt(x, sum)`, the block whose revert data the theorems above state. Checked
by the kernel on the code read from `solc`'s output. -/
theorem checkedAddPanicBranch :
    tallyCode.functions.lookup "checked_add_uint256"
      = some (.Def ["x", "y"] ["sum"]
          [.Let ["sum"] (some (.Call (.inl .ADD) [.Var "x", .Var "y"])),
           .If (.Call (.inl .GT) [.Var "x", .Var "sum"]) (panicBlock panicOverflow)]) := by
  kernel_rfl

#assert_proved checkedAddPanicBranch

/-! ## Control: the mutant -/

set_option maxHeartbeats 4000000 in
/-- In `TallyBuggy`, an addition above the cap credits all of `x` to the caller's count. -/
theorem mutantAddExceedsCap (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hne : countSlot caller ≠ .ofNat 1) (hxk : (slotOf σ (.ofNat 2)).toNat < x)
    (hc : (slotOf σ (countSlot caller)).toNat + x < 2 ^ 256)
    (ht : (slotOf σ (.ofNat 1)).toNat + x < 2 ^ 256) :
    slotAfter (countSlot caller) (callDispatcher 100 .none
      (txStateWith tallyBuggyCode σ caller ⟨0⟩ (calldataOf selAdd [x])))
      = some (.ofNat ((slotOf σ (countSlot caller)).toNat + x)) := by
  vc_prove

#assert_proved mutantAddExceedsCap

end RatsolTest.Tally
