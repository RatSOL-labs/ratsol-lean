import Ratsol.Abi.Selector

/-!
# Events

An event ends up in the log as an entry with topics and data. The first topic is the hash of the event's
canonical signature, unless the event is `anonymous`; then comes the ABI word of each `indexed`
argument, in order. The data is the ABI encoding of the others: for value types, their words, one after
the other.

A parameter of another type, such as a `string`, is encoded in more than one word, or hashed if it is
`indexed`. `EventParam.type` is `none` for it: the event can be emitted, but not described.
-/

namespace Ratsol.Abi

/-- A parameter of an event. -/
structure EventParam where
  /-- Its type, if it is a value type of the subset. -/
  type : Option SolType
  indexed : Bool
  deriving DecidableEq, Repr

/-- An event that a contract can emit. -/
structure Event where
  name : String
  params : List EventParam
  anonymous : Bool
  /-- keccak256 of its signature, as a number: the first topic of its entries, if it is not
  `anonymous`. -/
  topic : Nat
  deriving DecidableEq, Repr

/-- The event's canonical signature, if every parameter has a type of the subset. -/
def Event.signature? (e : Event) : Option String :=
  (e.params.mapM EventParam.type).map (signature e.name)

/-- keccak256 of the signature `sig`, as a number. Computed by native code only, like `selector`. -/
def eventTopic (sig : String) : Nat :=
  (ffi.KEC sig.toUTF8).data.toList.foldl (fun n b => 256 * n + b.toNat) 0

end Ratsol.Abi
