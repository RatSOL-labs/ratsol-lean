import EvmYul.Yul.Interpreter
import Ratsol.Layout.MemberSlot
import Ratsol.Layout.NestedMapping
import Ratsol.Layout.Packed
import Ratsol.Ghost.Sum
import Ratsol.Math.Signed

/-!
# What a specification expression means

`Ratsol.Spec.Resolve` turns each expression of a specification into a `Term` (a number) or a
`Formula` (a proposition), in which every name has been replaced by what it denotes: a parameter, a
bound variable, or a place in storage given by the storage layout. This module gives their meaning:
`Term.eval` is an integer and `Formula.holds` a proposition, about one call (`Env`): the storage
before and after it, the caller, `msg.value`, the arguments and the return values, the contract's
address and the values of its immutables.

Numbers are mathematical integers (`Int`): `+`, `-` and `*` never wrap around, and a negative result
is just negative. `/` rounds toward zero and `%` has the sign of the dividend, as in Solidity, except
that a zero divisor gives a number: `a / 0` is 0 and `a % 0` is `a`. `**` never wraps around either.
An address is the number it is, and a `bytesN` the number its bytes write in big-endian order. A
`bool` is a number that is true when it is not zero, which is how Solidity reads a stored `bool` byte
and how the ABI encodes one (0 or 1).
An `intN` is kept as its `N` bits, as an argument, a return value or a field in storage, and
`Term.signed` is the integer those bits stand for in two's complement (`Ratsol.Math.signedValue`).

Storage is read as the semantics stores it: the word in slot `k` is `σ.find? k`, or 0 if the slot is
absent (`slotWord`). A state variable that fills its slot is that word; a packed one is its bytes of
the word (`Ratsol.Layout.Field.get`); `m[k]` is the word at `mappingSlot p k`, and `m[a][b]` the word
at `mappingSlot (mappingSlot p a) b`. For a mapping to a struct, the member of `m[k]` in the struct's
`i`-th slot is read from the word at `mappingSlot p k + i` (`Ratsol.Layout.memberSlot`) in the same two ways
as a state variable.

An immutable is read from the word its name has in the contract's code, which the constructor sets once
(`Env.immutables`). `solc` keeps a value there as on the stack: an `address`, `uintN` or `intN` in the
low bits of the word, a `bytesN` in the high ones. The specification reads the bits of the type and
ignores the others, as the code does, so it says the same thing whatever they are.

Two formulas are not written in a specification: `apart` and `distinct`, what a theorem assumes of
keccak256 for the entries `m[a][b]` it names (`Ratsol.Layout.NestedMapping`). `Ratsol.Spec.Resolve`
adds them.
-/

namespace Ratsol.Spec

open EvmYul Ratsol.Layout

/-- The word in slot `k` of `σ`, as a number (0 if the slot is absent). -/
def slotWord (σ : Storage) (k : UInt256) : Nat := ((σ.find? k).getD (.ofNat 0)).toNat

open Classical in
/-- `c ? a : b`. Defined classically, so that any proposition can be the condition. -/
noncomputable def cond (c : Prop) (a b : Int) : Int := if c then a else b

theorem cond_pos {c : Prop} (h : c) (a b : Int) : cond c a b = a := by simp [cond, h]
theorem cond_neg {c : Prop} (h : ¬c) (a b : Int) : cond c a b = b := by simp [cond, h]

/-- Whether `b ^ k` is small enough to write down, at most `2 ^ 16` bits. A specification can ask for a
    power that needs more memory than there is, and nothing should try to compute that one. -/
def powerFits (b : Int) (k : Nat) : Bool := (b.natAbs.log2 + 1) * k ≤ 2 ^ 16

mutual
/-- A number. A state read says which storage it reads: `old` is the storage before the call. -/
inductive Term where
  | lit (n : Nat)
  /-- `msg.sender`. -/
  | sender
  /-- `msg.value`. -/
  | value
  /-- The `i`-th parameter. -/
  | param (i : Nat)
  /-- The variable bound by the `i`-th enclosing `forall`, counting from the innermost (0). -/
  | bound (i : Nat)
  /-- The `i`-th return value. -/
  | result (i : Nat)
  /-- A state variable that fills slot `slot`. -/
  | word (old : Bool) (slot : Nat)
  /-- A state variable packed in the bytes `f` of its slot. -/
  | field (old : Bool) (f : Field)
  /-- `m[key]` for the mapping `m` at slot `slot`, whose values fill their slots. -/
  | entry (old : Bool) (slot : Nat) (key : Term)
  /-- `m[outer][inner]` for the mapping of mappings `m` at slot `slot`, whose values fill their
      slots. -/
  | nested (old : Bool) (slot : Nat) (outer inner : Term)
  /-- A member of the struct `m[key]` that fills the struct's `i`-th slot, for the mapping `m` at slot
      `slot`. -/
  | member (old : Bool) (slot : Nat) (key : Term) (i : Nat)
  /-- A member of the struct `m[key]` packed in the bytes `f` of a slot; `f.slot` is its position in the
      struct. -/
  | memberField (old : Bool) (slot : Nat) (key : Term) (f : Field)
  /-- `sum(m)`: the sum of `m[a]` over every address `a`, for the mapping `m` at slot `slot`. -/
  | sum (old : Bool) (slot : Nat)
  /-- The `i`-th ghost variable, before the call. -/
  | ghost (i : Nat)
  /-- `address(this)`. -/
  | self
  /-- The immutable named by the word `name`, whose value fills its word. -/
  | immutable (name : Nat)
  /-- An immutable in the bytes `f` of its word; `f.slot` is the word that names it. -/
  | immutableField (f : Field)
  /-- The integer that `t`, a number of `bits` bits, stands for in two's complement. -/
  | signed (bits : Nat) (t : Term)
  | add (a b : Term)
  | sub (a b : Term)
  | mul (a b : Term)
  /-- `a / b`, rounded toward zero; `a / 0` is 0. -/
  | div (a b : Term)
  /-- `a % b`, with the sign of `a`, so that `a = b * (a / b) + a % b`; `a % 0` is `a`. -/
  | mod (a b : Term)
  /-- `a ** b`; 1 when `b` is negative, which Solidity does not allow. -/
  | pow (a b : Term)
  /-- `c ? a : b`. -/
  | ite (c : Formula) (a b : Term)

/-- A proposition. -/
inductive Formula where
  | tt
  | ff
  /-- A `bool`: the number is not zero. -/
  | isTrue (t : Term)
  | eq (a b : Term)
  | lt (a b : Term)
  | le (a b : Term)
  | not (p : Formula)
  | and (p q : Formula)
  | or (p q : Formula)
  | imp (p q : Formula)
  | iff (p q : Formula)
  /-- `forall (T x) body`: every `x < bound` (the values of `T`). -/
  | all (bound : Nat) (body : Formula)
  /-- The slot of `m[a][b]`, for `m` at slot `slot`, is none of the `n` static slots and not the slot
      of an entry of a mapping at one of them (`NestedSlotApart`). -/
  | apart (n slot : Nat) (a b : Term)
  /-- The slots of `m[a][b]` and `m'[c][d]`, for `m` at slot `p` and `m'` at slot `q`, are different
      unless the mappings and the keys are the same (`NestedSlotsDistinct`). -/
  | distinct (p : Nat) (a b : Term) (q : Nat) (c d : Term)
end

/-- One call, as the expressions see it. -/
structure Env where
  /-- The storage before the call. -/
  pre : Storage
  /-- The storage after the call (`pre` when there is no after, as in `reverts_if`). -/
  post : Storage
  caller : AccountAddress
  value : UInt256
  args : List Nat
  /-- The values of the enclosing `forall` variables, innermost first. -/
  bound : List Nat
  /-- The return values, in order. -/
  results : List Nat
  /-- The values of the ghost variables before the call, in the order they are declared. -/
  ghosts : List Int
  /-- The contract's address. -/
  self : AccountAddress
  /-- The values of the contract's immutables, by name. -/
  immutables : Storage

/-- The storage a state read uses. -/
def Env.storage (env : Env) : Bool → Storage
  | true => env.pre
  | false => env.post

mutual
noncomputable def Term.eval (env : Env) : Term → Int
  | .lit n => n
  | .sender => env.caller.val
  | .value => env.value.toNat
  | .param i => env.args.getD i 0
  | .bound i => env.bound.getD i 0
  | .result i => env.results.getD i 0
  | .word old p => slotWord (env.storage old) (.ofNat p)
  | .field old f => f.get (slotWord (env.storage old) (.ofNat f.slot))
  | .entry old p k => slotWord (env.storage old) (mappingSlot (.ofNat p) (.ofNat (k.eval env).toNat))
  | .nested old p a b => slotWord (env.storage old)
      (mappingSlot (mappingSlot (.ofNat p) (.ofNat (a.eval env).toNat)) (.ofNat (b.eval env).toNat))
  | .member old p k i => slotWord (env.storage old) (memberSlot (.ofNat p) (.ofNat (k.eval env).toNat) i)
  | .memberField old p k f => f.get
      (slotWord (env.storage old) (memberSlot (.ofNat p) (.ofNat (k.eval env).toNat) f.slot))
  | .sum old p => Ratsol.Ghost.mappingSum (slotWord (env.storage old)) p
  | .ghost i => env.ghosts.getD i 0
  | .self => env.self.val
  | .immutable n => slotWord env.immutables (.ofNat n)
  | .immutableField f => f.get (slotWord env.immutables (.ofNat f.slot))
  | .signed bits t => Ratsol.Math.signedValue bits (t.eval env).toNat
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .mul a b => a.eval env * b.eval env
  | .div a b => (a.eval env).tdiv (b.eval env)
  | .mod a b => (a.eval env).tmod (b.eval env)
  | .pow a b => a.eval env ^ (b.eval env).toNat
  | .ite c a b => cond (c.holds env) (a.eval env) (b.eval env)

noncomputable def Formula.holds (env : Env) : Formula → Prop
  | .tt => True
  | .ff => False
  | .isTrue t => t.eval env ≠ 0
  | .eq a b => a.eval env = b.eval env
  | .lt a b => a.eval env < b.eval env
  | .le a b => a.eval env ≤ b.eval env
  | .not p => ¬ p.holds env
  | .and p q => p.holds env ∧ q.holds env
  | .or p q => p.holds env ∨ q.holds env
  | .imp p q => p.holds env → q.holds env
  | .iff p q => (p.holds env ↔ q.holds env)
  | .all n body => ∀ x : Nat, x < n → body.holds { env with bound := x :: env.bound }
  | .apart n p a b => NestedSlotApart n p (a.eval env).toNat (b.eval env).toNat
  | .distinct p a b q c d => NestedSlotsDistinct p (a.eval env).toNat (b.eval env).toNat
      q (c.eval env).toNat (d.eval env).toNat
end

end Ratsol.Spec
