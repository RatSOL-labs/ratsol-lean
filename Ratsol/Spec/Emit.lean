import Ratsol.Abi.Types
import Ratsol.Spec.Term
import Ratsol.Yul.Harness

/-!
# What `emits` says about the log

The `emits` clauses of a function list the events of a call that does not revert: the log then holds
exactly one entry for each clause whose condition holds, in the order written, and no other entry
(`Emitted`). A function without such a clause says nothing about its events.

An `EmitSpec` is one checked clause. An entry stands for it (`ExpectedEvent.Matches`) if it is one the
contract's address emitted, with the event's topic, unless the event is `anonymous`, and the ABI words of
some values: those of the `indexed` arguments as topics, the others as data, 32 bytes each. The values
must be values of the arguments' types, and equal to the numbers the clause gives. So nothing wraps
around: `emits Paid(a - b)` holds of no log if `a < b` and `Paid` takes a `uint256`.
-/

namespace Ratsol.Spec

open EvmYul Ratsol.Abi

/-- The number of values of a type `T`: `forall (T x)` and a parameter of type `T` range over the
numbers below it (for `intN`, the integers in two's complement, `Term.signed`). -/
def _root_.Ratsol.Abi.SolType.bound : SolType → Nat
  | .uint bits | .int bits => 2 ^ bits
  | .fixedBytes size => 2 ^ (8 * size)
  | .address => 2 ^ 160
  | .bool => 2
  | .mapping _ _ | .struct _ => 0

/-- An argument of an `emits` clause. -/
structure EmitArg where
  type : SolType
  indexed : Bool
  /-- What the clause says of the argument's value, which is the innermost bound variable
      (`Term.bound 0`): that it is the one written. -/
  value : Formula

/-- A checked `emits` clause. -/
structure EmitSpec where
  /-- The first topic: `none` for an `anonymous` event. -/
  topic : Option Nat
  args : List EmitArg
  /-- The condition after `if`, `tt` if there is none. -/
  cond : Formula

/-- An argument of an event, on one call. -/
structure ExpectedArg where
  /-- Its values are the numbers below this one. -/
  bound : Nat
  /-- The ABI word of a value. -/
  encode : Nat → Nat
  indexed : Bool
  /-- Whether a value is the one the clause gives. -/
  holds : Nat → Prop

/-- An `emits` clause, on one call. -/
structure ExpectedEvent where
  topic : Option Nat
  args : List ExpectedArg
  cond : Prop

/-- What the clause says on the call `env`. -/
def EmitSpec.expected (env : Env) (e : EmitSpec) : ExpectedEvent :=
  { topic := e.topic
    args := e.args.map fun a =>
      { bound := a.type.bound
        encode := fun v => a.type.encode v
        indexed := a.indexed
        holds := fun v => a.value.holds { env with bound := v :: env.bound } }
    cond := e.cond.holds env }

/-- `w` is the ABI word of a value the clause allows. -/
def ExpectedArg.IsWord (a : ExpectedArg) (w : UInt256) : Prop :=
  ∃ v, v < a.bound ∧ w = .ofNat (a.encode v) ∧ a.holds v

/-- Of the words `ws` of the arguments `args`, those of the arguments that are `indexed`, or of those that
    are not. -/
def wordsWhere (indexed : Bool) : List ExpectedArg → List UInt256 → List UInt256
  | a :: args, w :: ws =>
    if a.indexed = indexed then w :: wordsWhere indexed args ws else wordsWhere indexed args ws
  | _, _ => []

/-- The bytes of the words `ws`, 32 each. -/
def dataBytes : List UInt256 → ByteArray
  | [] => .empty
  | w :: ws => w.toByteArray ++ dataBytes ws

/-- `ws` are words of the arguments, one for each. -/
def AreWords : List ExpectedArg → List UInt256 → Prop
  | [], [] => True
  | a :: args, w :: ws => a.IsWord w ∧ AreWords args ws
  | _, _ => False

/-- The log entry `l` is the event `e`, emitted by the contract at `self`. -/
def ExpectedEvent.Matches (e : ExpectedEvent) (self : AccountAddress) (l : LogEntry) : Prop :=
  ∃ ws, AreWords e.args ws ∧
    l.address = self ∧
    l.topics.toList = (e.topic.map UInt256.ofNat).toList ++ wordsWhere true e.args ws ∧
    l.data = dataBytes (wordsWhere false e.args ws)

open Classical in
/-- The log `logs` consists of the events of the list whose condition holds, in order. -/
def Emitted (self : AccountAddress) : List ExpectedEvent → List LogEntry → Prop
  | [], logs => logs = []
  | e :: es, logs =>
    if e.cond then
      match logs with
      | [] => False
      | l :: logs => e.Matches self l ∧ Emitted self es logs
    else Emitted self es logs

/-- `q`, and what the clauses `es` say of `logs`; just `q` if there are none. -/
def andEmitted (q : Prop) (es : List EmitSpec) (env : Env) (logs : List LogEntry) : Prop :=
  match es with
  | [] => q
  | es => q ∧ Emitted env.self (es.map (·.expected env)) logs

end Ratsol.Spec
