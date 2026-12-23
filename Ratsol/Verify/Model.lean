import Ratsol.Replay.Replay
import Ratsol.VC.Smt

/-!
# From a solver's answer to a counterexample

A query of an open goal (`Ratsol.VC.Smt.query`) ends with `(check-sat)` and `(get-value (...))` of
the constants that stand for the call. `answer` reads what the solver printed: `sat` and the values,
or nothing for any other answer. `counterexample` builds the call the values describe, for
`Ratsol.Replay.replay` to judge. Nothing here is trusted: a wrong reading only gives another call,
which the replay judges like any other.
-/

namespace Ratsol.Verify

open EvmYul Ratsol.Replay

/-- An S-expression of the solver's output. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Repr, BEq, Inhabited

/-- The tokens of `s`: parentheses and the atoms between them. -/
def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  for c in s.toList do
    if c == '(' || c == ')' || c.isWhitespace then
      unless cur.isEmpty do out := out.push cur
      cur := ""
      unless c.isWhitespace do out := out.push c.toString
    else cur := cur.push c
  unless cur.isEmpty do out := out.push cur
  return out.toList

/-- One S-expression from the front of `ts`, and the tokens after it; `fuel` bounds the depth. -/
def parseSExp : Nat → List String → Except String (SExp × List String)
  | 0, _ => .error "too deep"
  | _, [] => .error "unexpected end"
  | _, ")" :: _ => .error "unexpected )"
  | fuel + 1, "(" :: ts => do
    let mut ts := ts
    let mut xs : Array SExp := #[]
    for _ in [0:ts.length + 1] do
      match ts with
      | ")" :: rest => return (.list xs.toList, rest)
      | _ =>
        let (x, rest) ← parseSExp fuel ts
        xs := xs.push x
        ts := rest
    .error "unclosed ("
  | _, a :: ts => .ok (.atom a, ts)

/-- The integer an S-expression of the solver writes: a numeral or `(- n)`. -/
def SExp.int? : SExp → Option Int
  | .atom a => a.toNat?.map Int.ofNat
  | .list [.atom "-", .atom a] => a.toNat?.map (- Int.ofNat ·)
  | _ => none

/-- The values of `(get-value (...))`, `((c₁ v₁) (c₂ v₂) ...)`, that are integers. -/
def values (e : SExp) : Except String (List (String × Int)) :=
  match e with
  | .list pairs => pairs.filterMapM fun
    | .list [.atom c, v] => pure (v.int?.map (c, ·))
    | _ => .error "a value is not a pair"
  | _ => .error "the values are not a list"

/-- The solver's answer to a query: the values of a model if it answered `sat`, `none` otherwise
    (`unsat`, `unknown`, a timeout or an error). -/
def answer (out : String) : Except String (Option (List (String × Int))) := do
  match tokens out with
  | "sat" :: rest =>
    let (e, _) ← parseSExp (rest.length + 1) rest
    return some (← values e)
  | _ => return none

/-- The slot of the mapping at slot `p` inside a mapping, reached through the keys `keys`, the
    outermost first: `p` itself for no key, the slot keccak256 gives for the entry otherwise. -/
def innerSlot (p : Nat) (keys : List Nat) : Nat :=
  keys.foldl (fun s k => (Ratsol.Layout.mappingSlot (.ofNat s) (.ofNat k)).toNat) p

/-- The call a model describes. A constant the model does not give is 0. The caller is taken
    modulo `2^160` and the value modulo `2^256`, which the query's bounds already ensure; arguments
    and words are as given, which the query's bounds keep within their types too. An entry of a
    mapping inside a mapping is the entry, for its last key, of the inner mapping, whose slot
    keccak256 gives (`innerSlot`); the other keys become witnesses, so that `forall` tries them. -/
def counterexample (q : VC.Smt.Query) (model : List (String × Int)) : Counterexample :=
  let val (c : String) : Nat := ((model.lookup c).getD 0).toNat
  let opt (c : Option String) : Nat := (c.map val).getD 0
  let entry (p : Nat) (keys : List Nat) : Replay.Place :=
    .entry (innerSlot p keys.dropLast) (keys.getLastD 0)
  let outerKeys := q.storage.flatMap fun
    | (.entry _ keys, _) => (keys.map val).dropLast
    | _ => []
  { caller := ⟨opt q.caller % AccountAddress.size, Nat.mod_lt _ (by decide)⟩
    value := .ofNat (opt q.value)
    args := q.args.map opt
    storage := q.storage.map fun (p, w) => match p with
      | .slot n => (.slot n, val w)
      | .entry p keys => (entry p (keys.map val), val w)
    witnesses := q.witnesses.map val ++ outerKeys }

end Ratsol.Verify
