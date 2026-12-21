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
-/

namespace RatsolTest.Tally

open EvmYul EvmYul.Yul EvmYul.Yul.Ast Ratsol.UInt256 Ratsol.Abi Ratsol.Yul Ratsol.Layout

/-- The word in slot `k` of `σ` (0 if absent). -/
def slotOf (σ : Storage) (k : UInt256) : UInt256 := (σ.find? k).getD (.ofNat 0)

/-- The slot of `counts[a]`. -/
def countSlot (a : AccountAddress) : UInt256 := mappingSlot (.ofNat 0) (.ofNat a.val)

/-- Under collision freedom for Tally's three static slots, a count is never in slot 1, `total`. -/
theorem countSlot_ne_total (hinj : MappingSlotsInjective 3) (a : AccountAddress) :
    countSlot a ≠ .ofNat 1 :=
  hinj.ne_static (by decide) (by decide) a

/-- The hypothesis of the theorems below has a model, for Tally's three static slots. -/
example : ∃ f, SlotsInjective f 3 := slotsInjective_satisfiable 3 (by decide)

/-! ## An addition that fits -/

set_option maxRecDepth 200000 in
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
  intro r
  have hC : slotOf σ (countSlot caller) = .ofNat (slotOf σ (countSlot caller)).toNat :=
    (ofNat_toNat _).symm
  have hT : slotOf σ (.ofNat 1) = .ofNat (slotOf σ (.ofNat 1)).toNat := (ofNat_toNat _).symm
  have hK : slotOf σ (.ofNat 2) = .ofNat (slotOf σ (.ofNat 2)).toNat := (ofNat_toNat _).symm
  have hClt : (slotOf σ (countSlot caller)).toNat < 2 ^ 256 := (slotOf σ (countSlot caller)).val.isLt
  have hTlt : (slotOf σ (.ofNat 1)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 1)).val.isLt
  have hKlt : (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 2)).val.isLt
  generalize (slotOf σ (countSlot caller)).toNat = c at hC hc hClt ⊢
  generalize (slotOf σ (.ofNat 1)).toNat = t at hT ht hTlt ⊢
  generalize (slotOf σ (.ofNat 2)).toNat = k at hK hc ht hKlt ⊢
  have hx' : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have hc' : c % 2 ^ 256 = c := Nat.mod_eq_of_lt hClt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hk' : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hKlt
  have hne' := Ne.symm hne
  simp only [slotOf, countSlot] at hC hT hK hne hne'
  simp only [r, slotAfter, storageAfter, callDispatcher, txStateWith, tallyCode, selAdd, countSlot]
  by_cases hxk : x < k
  · rw [Nat.min_eq_left (by omega)] at hc ht ⊢
    have hcs : (c + x) % 2 ^ 256 = c + x := Nat.mod_eq_of_lt hc
    have hts : (t + x) % 2 ^ 256 = t + x := Nat.mod_eq_of_lt ht
    have hovc := add_overflow_eq_false c x hClt hx hc
    have hovt := add_overflow_eq_false t x hTlt hx ht
    simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hts hovc hovt
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hts, hovc, hovt, hxk,
      Account.find?_updateStorage_of_ne _ _ hne', Account.find?_updateStorage_of_ne _ _ hne,
      Account.getD_find?_updateStorage]
  · rw [Nat.min_eq_right (by omega)] at hc ht ⊢
    have hcs : (c + k) % 2 ^ 256 = c + k := Nat.mod_eq_of_lt hc
    have hts : (t + k) % 2 ^ 256 = t + k := Nat.mod_eq_of_lt ht
    have hovc := add_overflow_eq_false c k hClt hKlt hc
    have hovt := add_overflow_eq_false t k hTlt hKlt ht
    simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hts hovc hovt
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hts, hovc, hovt, hxk,
      Account.find?_updateStorage_of_ne _ _ hne', Account.find?_updateStorage_of_ne _ _ hne,
      Account.getD_find?_updateStorage]

#assert_proved addCredits

set_option maxRecDepth 200000 in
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
  have hC : slotOf σ (countSlot caller) = .ofNat (slotOf σ (countSlot caller)).toNat :=
    (ofNat_toNat _).symm
  have hT : slotOf σ (.ofNat 1) = .ofNat (slotOf σ (.ofNat 1)).toNat := (ofNat_toNat _).symm
  have hK : slotOf σ (.ofNat 2) = .ofNat (slotOf σ (.ofNat 2)).toNat := (ofNat_toNat _).symm
  have hClt : (slotOf σ (countSlot caller)).toNat < 2 ^ 256 := (slotOf σ (countSlot caller)).val.isLt
  have hTlt : (slotOf σ (.ofNat 1)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 1)).val.isLt
  have hKlt : (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 2)).val.isLt
  generalize (slotOf σ (countSlot caller)).toNat = c at hC hc hClt ⊢
  generalize (slotOf σ (.ofNat 1)).toNat = t at hT ht hTlt ⊢
  generalize (slotOf σ (.ofNat 2)).toNat = k at hK hc ht hKlt ⊢
  have hx' : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have hc' : c % 2 ^ 256 = c := Nat.mod_eq_of_lt hClt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hk' : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hKlt
  have hne' := Ne.symm hne
  simp only [slotOf, countSlot] at hC hT hK hne hne' hj1 ⊢
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, tallyCode, selAdd]
  by_cases hxk : x < k
  · rw [Nat.min_eq_left (by omega)] at hc ht
    have hcs : (c + x) % 2 ^ 256 = c + x := Nat.mod_eq_of_lt hc
    have hts : (t + x) % 2 ^ 256 = t + x := Nat.mod_eq_of_lt ht
    have hovc := add_overflow_eq_false c x hClt hx hc
    have hovt := add_overflow_eq_false t x hTlt hx ht
    simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hts hovc hovt
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hts, hovc, hovt, hxk,
      Account.find?_updateStorage_of_ne _ _ hne', Account.find?_updateStorage_of_ne _ _ hne,
      Account.find?_updateStorage_of_ne _ _ hj1, Account.find?_updateStorage_of_ne _ _ hj2]
  · rw [Nat.min_eq_right (by omega)] at hc ht
    have hcs : (c + k) % 2 ^ 256 = c + k := Nat.mod_eq_of_lt hc
    have hts : (t + k) % 2 ^ 256 = t + k := Nat.mod_eq_of_lt ht
    have hovc := add_overflow_eq_false c k hClt hKlt hc
    have hovt := add_overflow_eq_false t k hTlt hKlt ht
    simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hts hovc hovt
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hts, hovc, hovt, hxk,
      Account.find?_updateStorage_of_ne _ _ hne', Account.find?_updateStorage_of_ne _ _ hne,
      Account.find?_updateStorage_of_ne _ _ hj1, Account.find?_updateStorage_of_ne _ _ hj2]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- If the caller's count would overflow, `add(x)` reverts with `Panic(0x11)`. -/
theorem addCountOverflowReverts (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hc : 2 ^ 256 ≤ (slotOf σ (countSlot caller)).toNat + min x (slotOf σ (.ofNat 2)).toNat) :
    revertData (callDispatcher 100 .none
      (txStateWith tallyCode σ caller ⟨0⟩ (calldataOf selAdd [x])))
      = some (panicData panicOverflow) := by
  have hC : slotOf σ (countSlot caller) = .ofNat (slotOf σ (countSlot caller)).toNat :=
    (ofNat_toNat _).symm
  have hT : slotOf σ (.ofNat 1) = .ofNat (slotOf σ (.ofNat 1)).toNat := (ofNat_toNat _).symm
  have hK : slotOf σ (.ofNat 2) = .ofNat (slotOf σ (.ofNat 2)).toNat := (ofNat_toNat _).symm
  have hClt : (slotOf σ (countSlot caller)).toNat < 2 ^ 256 := (slotOf σ (countSlot caller)).val.isLt
  have hTlt : (slotOf σ (.ofNat 1)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 1)).val.isLt
  have hKlt : (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 2)).val.isLt
  generalize (slotOf σ (countSlot caller)).toNat = c at hC hc hClt ⊢
  generalize (slotOf σ (.ofNat 1)).toNat = t at hT hTlt
  generalize (slotOf σ (.ofNat 2)).toNat = k at hK hc hKlt ⊢
  have hx' : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have hc' : c % 2 ^ 256 = c := Nat.mod_eq_of_lt hClt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hk' : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hKlt
  simp only [slotOf, countSlot] at hC hT hK
  simp only [revertData, callDispatcher, txStateWith, tallyCode, selAdd]
  by_cases hxk : x < k
  · rw [Nat.min_eq_left (by omega)] at hc
    have hovc := add_overflow_eq_true c x hClt hx hc
    simp only [Nat.reducePow] at hx' hc' ht' hk' hovc
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hovc, hxk]
    -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
    rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
        = panicSelector * 2 ^ 224 from rfl]
    exact panic_H_return _ panicOverflow
  · rw [Nat.min_eq_right (by omega)] at hc
    have hovc := add_overflow_eq_true c k hClt hKlt hc
    simp only [Nat.reducePow] at hx' hc' ht' hk' hovc
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hovc, hxk]
    -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
    rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
        = panicSelector * 2 ^ 224 from rfl]
    exact panic_H_return _ panicOverflow

#assert_proved addCountOverflowReverts

set_option maxRecDepth 200000 in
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
  have hC : slotOf σ (countSlot caller) = .ofNat (slotOf σ (countSlot caller)).toNat :=
    (ofNat_toNat _).symm
  have hT : slotOf σ (.ofNat 1) = .ofNat (slotOf σ (.ofNat 1)).toNat := (ofNat_toNat _).symm
  have hK : slotOf σ (.ofNat 2) = .ofNat (slotOf σ (.ofNat 2)).toNat := (ofNat_toNat _).symm
  have hClt : (slotOf σ (countSlot caller)).toNat < 2 ^ 256 := (slotOf σ (countSlot caller)).val.isLt
  have hTlt : (slotOf σ (.ofNat 1)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 1)).val.isLt
  have hKlt : (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 2)).val.isLt
  generalize (slotOf σ (countSlot caller)).toNat = c at hC hc hClt ⊢
  generalize (slotOf σ (.ofNat 1)).toNat = t at hT ht hTlt ⊢
  generalize (slotOf σ (.ofNat 2)).toNat = k at hK hc ht hKlt ⊢
  have hx' : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have hc' : c % 2 ^ 256 = c := Nat.mod_eq_of_lt hClt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hk' : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hKlt
  have hne' := Ne.symm hne
  simp only [slotOf, countSlot] at hC hT hK hne hne'
  simp only [revertData, callDispatcher, txStateWith, tallyCode, selAdd]
  by_cases hxk : x < k
  · rw [Nat.min_eq_left (by omega)] at hc ht
    have hcs : (c + x) % 2 ^ 256 = c + x := Nat.mod_eq_of_lt hc
    have hovc := add_overflow_eq_false c x hClt hx hc
    have hovt := add_overflow_eq_true t x hTlt hx ht
    simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hovc hovt
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hovc, hovt, hxk,
      Account.find?_updateStorage_of_ne _ _ hne']
    -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
    rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
        = panicSelector * 2 ^ 224 from rfl]
    exact panic_H_return _ panicOverflow
  · rw [Nat.min_eq_right (by omega)] at hc ht
    have hcs : (c + k) % 2 ^ 256 = c + k := Nat.mod_eq_of_lt hc
    have hovc := add_overflow_eq_false c k hClt hKlt hc
    have hovt := add_overflow_eq_true t k hTlt hKlt ht
    simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hovc hovt
    mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hovc, hovt, hxk,
      Account.find?_updateStorage_of_ne _ _ hne']
    -- The selector word `shl(224, 0x4e487b71)`, as `yul_exec` leaves it.
    rw [show (35408467139433450592217433187231851964531694900788300625387963629091585785856 : Nat)
        = panicSelector * 2 ^ 224 from rfl]
    exact panic_H_return _ panicOverflow

#assert_proved addTotalOverflowReverts

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- `add` is not payable: any `msg.value ≠ 0` reverts. -/
theorem addValueReverts (σ : Storage) (caller : AccountAddress) (value : UInt256) (x : Nat)
    (hv : value ≠ UInt256.ofNat 0) :
    callReverted (callDispatcher 100 .none
      (txStateWith tallyCode σ caller value (calldataOf selAdd [x]))) = true := by
  simp only [callReverted, callDispatcher, txStateWith, tallyCode, selAdd]
  yul_exec [hv]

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

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- In `TallyBuggy`, an addition above the cap credits all of `x` to the caller's count. -/
theorem mutantAddExceedsCap (σ : Storage) (caller : AccountAddress) (x : Nat) (hx : x < 2 ^ 256)
    (hne : countSlot caller ≠ .ofNat 1) (hxk : (slotOf σ (.ofNat 2)).toNat < x)
    (hc : (slotOf σ (countSlot caller)).toNat + x < 2 ^ 256)
    (ht : (slotOf σ (.ofNat 1)).toNat + x < 2 ^ 256) :
    slotAfter (countSlot caller) (callDispatcher 100 .none
      (txStateWith tallyBuggyCode σ caller ⟨0⟩ (calldataOf selAdd [x])))
      = some (.ofNat ((slotOf σ (countSlot caller)).toNat + x)) := by
  have hC : slotOf σ (countSlot caller) = .ofNat (slotOf σ (countSlot caller)).toNat :=
    (ofNat_toNat _).symm
  have hT : slotOf σ (.ofNat 1) = .ofNat (slotOf σ (.ofNat 1)).toNat := (ofNat_toNat _).symm
  have hK : slotOf σ (.ofNat 2) = .ofNat (slotOf σ (.ofNat 2)).toNat := (ofNat_toNat _).symm
  have hClt : (slotOf σ (countSlot caller)).toNat < 2 ^ 256 := (slotOf σ (countSlot caller)).val.isLt
  have hTlt : (slotOf σ (.ofNat 1)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 1)).val.isLt
  have hKlt : (slotOf σ (.ofNat 2)).toNat < 2 ^ 256 := (slotOf σ (.ofNat 2)).val.isLt
  generalize (slotOf σ (countSlot caller)).toNat = c at hC hc hClt ⊢
  generalize (slotOf σ (.ofNat 1)).toNat = t at hT ht hTlt
  generalize (slotOf σ (.ofNat 2)).toNat = k at hK hxk hKlt
  have hx' : x % 2 ^ 256 = x := Nat.mod_eq_of_lt hx
  have hc' : c % 2 ^ 256 = c := Nat.mod_eq_of_lt hClt
  have ht' : t % 2 ^ 256 = t := Nat.mod_eq_of_lt hTlt
  have hk' : k % 2 ^ 256 = k := Nat.mod_eq_of_lt hKlt
  have hne' := Ne.symm hne
  have hgt : (k < x) = True := eq_true hxk
  have hcs : (c + x) % 2 ^ 256 = c + x := Nat.mod_eq_of_lt hc
  have hts : (t + x) % 2 ^ 256 = t + x := Nat.mod_eq_of_lt ht
  have hovc := add_overflow_eq_false c x hClt hx hc
  have hovt := add_overflow_eq_false t x hTlt hx ht
  simp only [Nat.reducePow] at hx' hc' ht' hk' hcs hts hovc hovt
  simp only [slotOf, countSlot] at hC hT hK hne hne'
  simp only [slotAfter, storageAfter, callDispatcher, txStateWith, tallyBuggyCode, selAdd, countSlot]
  mapping_exec [hx', hc', ht', hk', hC, hT, hK, hcs, hts, hovc, hovt, hgt,
    Account.find?_updateStorage_of_ne _ _ hne', Account.find?_updateStorage_of_ne _ _ hne,
    Account.getD_find?_updateStorage]

#assert_proved mutantAddExceedsCap

end RatsolTest.Tally
