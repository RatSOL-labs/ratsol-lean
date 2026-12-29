/-!
# Solidity types of the supported subset

The state variables and function parameters Ratsol handles so far have these types:

- `uint8`, `uint16`, ..., `uint256` (`uint` is `uint256`);
- `int8`, `int16`, ..., `int256` (`int` is `int256`);
- `bytes1`, `bytes2`, ..., `bytes32`;
- `address` (as a value: Ratsol does not model calls to it);
- `bool`;
- `mapping(K => V)`, where the key `K` is one of the types above and the value `V` is any type here;
- a `struct`, by its name. Its members are not part of the type: `Ratsol.Layout.StructDecl` lists them,
  and what is said about a struct is said about each of its members.

Anything else (arrays, `bytes`, `string`, `address payable`, ...) is outside
the subset: reading it from `solc`'s output fails with an error instead of being guessed.

For each type, `name` is the name `solc` prints for it (`typeDescriptions.typeString` in the AST,
`label` in `storageLayout`). For the value types it is also the canonical ABI name that function
signatures, and so selectors, are built from. `storageSize` is the number of bytes the type takes in
storage (the Solidity documentation, "Layout of State Variables in Storage"): a value type uses only
as many bytes as it needs, and a mapping takes a whole slot of its own.

A value of a value type is a number, and `encode` is the word that stands for it in the ABI. For most
types that is the number itself. A `bytesN` is the number its `N` bytes write in big-endian order,
which is what its field in storage holds, but the ABI, like the stack, keeps the bytes at the high end
of the word, followed by zeros: the word is the number times `2 ^ (8 * (32 - N))`. An `intN` is
the number its `N` bits write, the integer in two's complement modulo `2 ^ N`, which is also what its
field in storage holds; the word is the same integer in two's complement on 256 bits, so for a negative
one the bits above the `N` are ones. `decode` reads the value back from its word.
-/

namespace Ratsol.Abi

/-- The word, as a number, that stands for the same integer in two's complement as the `bits`-bit number
`x`: the bits above the `bits` are copies of its highest bit. -/
def signExtend (bits x : Nat) : Nat :=
  if x < 2 ^ (bits - 1) then x else x + (2 ^ 256 - 2 ^ bits)

/-- A word is its own sign extension. -/
theorem signExtend_word (x : Nat) : signExtend 256 x = x := by
  unfold signExtend; split <;> simp

inductive SolType where
  /-- An unsigned integer of `bits` bits. -/
  | uint (bits : Nat)
  /-- A signed integer of `bits` bits. -/
  | int (bits : Nat)
  /-- `bytesN`, for `N = size`: `size` bytes. -/
  | fixedBytes (size : Nat)
  | address
  | bool
  | mapping (key value : SolType)
  /-- The struct `solc` names `name`, with the contract or library it is declared in: `Vault.Position`. -/
  | struct (name : String)
  deriving DecidableEq, Repr, Inhabited

namespace SolType

/-- Value types: the types that fit in one word and are stored in place. -/
def IsValue : SolType → Prop
  | uint _ | int _ | fixedBytes _ | address | bool => True
  | mapping _ _ | struct _ => False

instance : DecidablePred IsValue := fun t => by cases t <;> unfold IsValue <;> infer_instance

/-- A type of the subset: `uintN` and `intN` need `N` to be a multiple of 8 from 8 to 256, `bytesN` needs
`N` from 1 to 32, and a mapping's key must be a value type. -/
def WellFormed : SolType → Prop
  | uint bits | int bits => 8 ≤ bits ∧ bits ≤ 256 ∧ bits % 8 = 0
  | fixedBytes size => 1 ≤ size ∧ size ≤ 32
  | address | bool | struct _ => True
  | mapping key value => key.IsValue ∧ key.WellFormed ∧ value.WellFormed

instance decWellFormed : DecidablePred WellFormed
  | uint _ | int _ | fixedBytes _ | address | bool | struct _ => by unfold WellFormed; infer_instance
  | mapping key value =>
    have := decWellFormed key; have := decWellFormed value
    by unfold WellFormed; infer_instance

/-- The name `solc` prints for the type. -/
def name : SolType → String
  | uint bits => "uint" ++ toString bits
  | int bits => "int" ++ toString bits
  | fixedBytes size => "bytes" ++ toString size
  | address => "address"
  | bool => "bool"
  | mapping key value => "mapping(" ++ key.name ++ " => " ++ value.name ++ ")"
  | struct name => "struct " ++ name

/-- Bytes the type takes in storage. For a struct, whose members each have a place of their own, this is
only the least it takes: a slot. -/
def storageSize : SolType → Nat
  | uint bits | int bits => bits / 8
  | fixedBytes size => size
  | address => 20
  | bool => 1
  | mapping _ _ | struct _ => 32

/-- The ABI word of the value `x` of the type, as a number. -/
def encode : SolType → Nat → Nat
  | int bits, x => signExtend bits x
  | fixedBytes size, x => 2 ^ (8 * (32 - size)) * x
  | _, x => x

/-- The value of the type that the ABI word `w` stands for, if it stands for one: a word that does not
is one whose value `encode` gives another word for. -/
def decode : SolType → Nat → Nat
  | int bits, w => w % 2 ^ bits
  | fixedBytes size, w => w / 2 ^ (8 * (32 - size))
  | _, w => w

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
  | 'i' :: 'n' :: 't' :: ds => do
    let bits ← digits? ds
    if (int bits).WellFormed then some (int bits) else none
  | 'b' :: 'y' :: 't' :: 'e' :: 's' :: ds => do
    let size ← digits? ds
    if (fixedBytes size).WellFormed then some (fixedBytes size) else none
  | _ => none

end SolType

/-- The ABI words of the arguments `xs` of the types `ts`. -/
def encodeArgs : List SolType → List Nat → List Nat
  | t :: ts, x :: xs => t.encode x :: encodeArgs ts xs
  | _, _ => []

theorem encodeArgs_nil (xs : List Nat) : encodeArgs [] xs = [] := by cases xs <;> rfl

theorem encodeArgs_cons (t : SolType) (ts : List SolType) (x : Nat) (xs : List Nat) :
    encodeArgs (t :: ts) (x :: xs) = t.encode x :: encodeArgs ts xs := rfl

end Ratsol.Abi
