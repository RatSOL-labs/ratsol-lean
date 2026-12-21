/-!
# Solidity types of the supported subset

The state variables and function parameters Ratsol handles so far have these types:

- `uint8`, `uint16`, ..., `uint256` (`uint` is `uint256`);
- `address` (as a value: Ratsol does not model calls to it);
- `bool`;
- `mapping(K => V)`, where the key `K` is one of the types above and the value `V` is any type here.

Anything else (signed integers, `bytesN`, arrays, structs, strings, `address payable`, ...) is outside
the subset: reading it from `solc`'s output fails with an error instead of being guessed.

For each type, `name` is the name `solc` prints for it (`typeDescriptions.typeString` in the AST,
`label` in `storageLayout`). For the value types it is also the canonical ABI name that function
signatures, and so selectors, are built from. `storageSize` is the number of bytes the type takes in
storage (the Solidity documentation, "Layout of State Variables in Storage"): a value type uses only
as many bytes as it needs, and a mapping takes a whole slot of its own.
-/

namespace Ratsol.Abi

inductive SolType where
  /-- An unsigned integer of `bits` bits. -/
  | uint (bits : Nat)
  | address
  | bool
  | mapping (key value : SolType)
  deriving DecidableEq, Repr, Inhabited

namespace SolType

/-- Value types: the types that fit in one word and are stored in place. -/
def IsValue : SolType → Prop
  | uint _ | address | bool => True
  | mapping _ _ => False

instance : DecidablePred IsValue := fun t => by cases t <;> unfold IsValue <;> infer_instance

/-- A type of the subset: `uintN` needs `N` to be a multiple of 8 from 8 to 256, and a mapping's key
must be a value type. -/
def WellFormed : SolType → Prop
  | uint bits => 8 ≤ bits ∧ bits ≤ 256 ∧ bits % 8 = 0
  | address | bool => True
  | mapping key value => key.IsValue ∧ key.WellFormed ∧ value.WellFormed

instance decWellFormed : DecidablePred WellFormed
  | uint _ | address | bool => by unfold WellFormed; infer_instance
  | mapping key value =>
    have := decWellFormed key; have := decWellFormed value
    by unfold WellFormed; infer_instance

/-- The name `solc` prints for the type. -/
def name : SolType → String
  | uint bits => "uint" ++ toString bits
  | address => "address"
  | bool => "bool"
  | mapping key value => "mapping(" ++ key.name ++ " => " ++ value.name ++ ")"

/-- Bytes the type takes in storage. -/
def storageSize : SolType → Nat
  | uint bits => bits / 8
  | address => 20
  | bool => 1
  | mapping _ _ => 32

theorem storageSize_pos {t : SolType} (h : t.WellFormed) : 0 < t.storageSize := by
  cases t <;> simp [WellFormed, storageSize] at * <;> omega

theorem storageSize_le {t : SolType} (h : t.WellFormed) : t.storageSize ≤ 32 := by
  cases t <;> simp [WellFormed, storageSize] at * <;> omega

/-- The value of decimal digits, if `ds` is a non-empty list of them without a leading zero. -/
def digits? : List Char → Option Nat
  | [] => none
  | '0' :: _ :: _ => none
  | ds => if ds.all Char.isDigit then some (ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
    else none

/-- The elementary type `solc` names `s`, if it is in the subset. -/
def ofElementaryName? (s : String) : Option SolType :=
  match s.toList with
  | ['a', 'd', 'd', 'r', 'e', 's', 's'] => some address
  | ['b', 'o', 'o', 'l'] => some bool
  | 'u' :: 'i' :: 'n' :: 't' :: ds => do
    let bits ← digits? ds
    if (uint bits).WellFormed then some (uint bits) else none
  | _ => none

end SolType

end Ratsol.Abi
