import Ratsol.Spec.Term

/-!
# The entries of mappings inside mappings that a specification names

`MappingSlotsInjective` says nothing about the slot of `m[a][b]`, and no such property can hold for
every pair of addresses (`Ratsol.Layout.NestedMapping`). So the theorem about a function assumes it for
the entries its specification names, and this module lists them:

- `Formula.nestedEntries`: the entries a formula reads, with their keys. A key is `msg.sender`,
  `address(this)`, `address(0)`, a parameter, a state variable, an immutable or a `forall` variable
  (`Term.isNestedKey`);
- `closedEntries`: those whose keys the call determines (no `forall` variable), each once, with a state
  variable read before the call;
- `slotFacts`: what is assumed of a list of entries: each is `apart` from the static slots and from
  the entries of the other mappings, and every two are `distinct`.

An entry with a `forall` variable as a key is a different one for each value of the variable. What is
assumed of it is said inside the `forall`, about that value: a property of all the values together
would be false when both keys vary.
-/

namespace Ratsol.Spec

/-- `m[outer][inner]`, for the mapping of mappings `m` at slot `slot`. -/
structure NestedEntry where
  slot : Nat
  outer : Term
  inner : Term

/-- The terms that can be a key of `m[a][b]`. The only number that is an address is 0, for `address(0)`. -/
def Term.isNestedKey : Term → Bool
  | .sender | .param _ | .bound _ | .field _ _ | .self | .immutableField _ | .lit 0 => true
  | _ => false

/-- Whether a key is the variable of a `forall`. -/
def Term.isBound : Term → Bool
  | .bound _ => true
  | _ => false

/-- A key as it is before the call. -/
def Term.keyBefore : Term → Term
  | .field _ f => .field true f
  | t => t

/-- Whether two keys are written alike. -/
def Term.sameKey : Term → Term → Bool
  | .sender, .sender | .self, .self => true
  | .lit m, .lit n => m == n
  | .param i, .param j | .bound i, .bound j => i == j
  | .field o f, .field o' f' => o == o' && decide (f = f')
  | .immutableField f, .immutableField f' => decide (f = f')
  | _, _ => false

namespace NestedEntry

def same (e e' : NestedEntry) : Bool :=
  e.slot == e'.slot && e.outer.sameKey e'.outer && e.inner.sameKey e'.inner

/-- Whether a `forall` variable is one of the keys. -/
def isBound (e : NestedEntry) : Bool := e.outer.isBound || e.inner.isBound

end NestedEntry

mutual
/-- The entries `m[a][b]` that `t` reads; those under a `forall` only if `under`. -/
def Term.nestedEntries (under : Bool) : Term → List NestedEntry
  | .nested _ p a b => [⟨p, a, b⟩]
  | .entry _ _ k | .member _ _ k _ | .memberField _ _ k _ => k.nestedEntries under
  | .signed _ t => t.nestedEntries under
  | .add a b => a.nestedEntries under ++ b.nestedEntries under
  | .sub a b => a.nestedEntries under ++ b.nestedEntries under
  | .mul a b => a.nestedEntries under ++ b.nestedEntries under
  | .div a b => a.nestedEntries under ++ b.nestedEntries under
  | .mod a b => a.nestedEntries under ++ b.nestedEntries under
  | .pow a b => a.nestedEntries under ++ b.nestedEntries under
  | .ite c a b => c.nestedEntries under ++ a.nestedEntries under ++ b.nestedEntries under
  | _ => []

/-- The entries `m[a][b]` that `p` reads; those under a `forall` only if `under`. -/
def Formula.nestedEntries (under : Bool) : Formula → List NestedEntry
  | .isTrue t => t.nestedEntries under
  | .eq a b => a.nestedEntries under ++ b.nestedEntries under
  | .lt a b => a.nestedEntries under ++ b.nestedEntries under
  | .le a b => a.nestedEntries under ++ b.nestedEntries under
  | .not p => p.nestedEntries under
  | .and p q => p.nestedEntries under ++ q.nestedEntries under
  | .or p q => p.nestedEntries under ++ q.nestedEntries under
  | .imp p q => p.nestedEntries under ++ q.nestedEntries under
  | .iff p q => p.nestedEntries under ++ q.nestedEntries under
  | .all _ body => if under then body.nestedEntries under else []
  | _ => []
end

/-- The entries of a list, each once. -/
def distinctEntries : List NestedEntry → List NestedEntry
  | [] => []
  | e :: es =>
    let es := distinctEntries es
    if es.any e.same then es else e :: es

/-- The entries of a list whose keys the call determines, with a state variable read before the
    call, each once. -/
def closedEntries (es : List NestedEntry) : List NestedEntry :=
  distinctEntries ((es.filter (!·.isBound)).map fun e =>
    { e with outer := e.outer.keyBefore, inner := e.inner.keyBefore })

/-- What a theorem about a contract with `n` static slots assumes of the slots of the entries in the
    second list: each is `apart`, and `distinct` from the others and from those in the first list. -/
def slotFacts (n : Nat) : List NestedEntry → List NestedEntry → List Formula
  | _, [] => []
  | known, e :: es => .apart n e.slot e.outer e.inner ::
      known.map (fun k => .distinct e.slot e.outer e.inner k.slot k.outer k.inner) ++
        slotFacts n (e :: known) es

/-- The keys of the entries that a conjunction of `slotFacts` is about. -/
def Formula.apartKeys : Formula → List Term
  | .apart _ _ a b => [a, b]
  | .and p q => p.apartKeys ++ q.apartKeys
  | _ => []

end Ratsol.Spec
