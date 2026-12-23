import RatsolTest.Range.Code
import Ratsol

/-!
# Range example: the packed fields

Range's four state variables, as `Ratsol.Layout.layout` places them (`fields_layout`); `lake exe
crossCheck` checks that `solc`'s `storageLayout` places them the same way:

| Variable | Type | Slot | Offset | Bytes |
|---|---|---|---|---|
| `low` | `uint128` | 0 | 0 | 16 |
| `high` | `uint128` | 0 | 16 | 16 |
| `keeper` | `address` | 1 | 0 | 20 |
| `frozen` | `bool` | 1 | 20 | 1 |

`word σ k` is the word in slot `k` as a number, the form the theorems about `include` and
`setFrozen` state the fields in.
-/

namespace RatsolTest.Range

open EvmYul Ratsol.Layout

@[vc_unfold] def lowField : Field := ⟨0, 0, 16⟩
@[vc_unfold] def highField : Field := ⟨0, 16, 16⟩
@[vc_unfold] def keeperField : Field := ⟨1, 0, 20⟩
@[vc_unfold] def frozenField : Field := ⟨1, 20, 1⟩

/-- The fields are the ones the layout rule gives Range's declarations. -/
theorem fields_layout :
    (layout stateVars).map Placed.field = [lowField, highField, keeperField, frozenField] := by decide

theorem lowField_disjoint_highField : lowField.Disjoint highField := .inl (Nat.le_refl _)
theorem keeperField_disjoint_frozenField : keeperField.Disjoint frozenField := .inl (Nat.le_refl _)

/-- The word in slot `k` of storage `σ`, as a number (0 if the slot is absent). -/
@[vc_unfold] def word (σ : Storage) (k : Nat) : Nat := ((σ.find? (.ofNat k)).getD (.ofNat 0)).toNat

theorem word_lt (σ : Storage) (k : Nat) : word σ k < 2 ^ 256 :=
  ((σ.find? (.ofNat k)).getD (.ofNat 0)).val.isLt

/-- The slot, as `sload` reads it. -/
theorem getD_find?_eq_word (σ : Storage) (k : Nat) :
    (σ.find? (.ofNat k)).getD (.ofNat 0) = .ofNat (word σ k) :=
  (Ratsol.UInt256.ofNat_toNat _).symm

end RatsolTest.Range
