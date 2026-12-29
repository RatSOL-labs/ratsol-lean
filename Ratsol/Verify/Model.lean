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

/-- At most this many entries are added to make up a sum (`fillSums`). -/
def fillerLimit : Nat := 16

/-- The sum of the words of the entries of the mapping at slot `p` in `storage`, for address keys,
    each key once with its last word. -/
def entriesSum (storage : List (Replay.Place × Nat)) (p : Nat) : Nat :=
  let last := storage.foldl (init := ([] : List (Nat × Nat))) fun acc (place, w) =>
    match place with
    | .entry q k => if q == p && k < 2 ^ 160 then (k, w % 2 ^ 256) :: acc.filter (·.1 != k) else acc
    | .slot _ | .member _ _ _ => acc
  (last.map (·.2)).sum

/-- `cx` with entries of the mapping at slot `p` added, for addresses it does not use, so that the
    sum of the mapping's entries is `total`: words of at most `2 ^ 256 - 1`, at the largest unused
    addresses. Unchanged if the sum is already `total` or more, or if more than `fillerLimit`
    entries would be needed. -/
def fillSum (cx : Counterexample) (p total : Nat) : Counterexample := Id.run do
  let rest := total - entriesSum cx.storage p
  if rest = 0 || rest > fillerLimit * (2 ^ 256 - 1) then return cx
  let used := cx.candidates
  let mut rest := rest
  let mut a := 2 ^ 160 - 1
  let mut added : List (Replay.Place × Nat) := []
  for _ in [0:fillerLimit + used.length] do
    if rest = 0 then break
    if !used.contains a then
      let w := min rest (2 ^ 256 - 1)
      added := added ++ [(.entry p a, w)]
      rest := rest - w
    a := a - 1
  return { cx with storage := cx.storage ++ added }

/-- Calldata for `fallback` of the given size, or of 4 bytes if it is larger, since the code reads no
    more than that: `selector`, or zeros if the size is too small for one. -/
def unmatchedCalldata (size selector : Nat) : ByteArray :=
  ⟨if size < 4 then Array.replicate size 0 else (Ratsol.Abi.beBytes 4 selector).toArray⟩

/-- The call a model describes. A constant the model does not give is 0. The caller is taken
    modulo `2^160` and the value modulo `2^256`, which the query's bounds already ensure; arguments
    and words are as given, which the query's bounds keep within their types too. An entry of a
    mapping inside a mapping is the entry, for its last key, of the inner mapping, whose slot
    keccak256 gives (`innerSlot`); the other keys become witnesses, so that `forall` tries them. The
    ghost variables are as the model gives them, and each sum over a mapping before the call is made
    up with entries for other addresses (`fillSum`), as the query allows: it only bounds a sum from
    below by the entries it reads. The contract is at the address the model gives, and at `contractAddr` if
    the query has none; the words of its immutables are as given. -/
def counterexample (q : VC.Smt.Query) (model : List (String × Int)) : Counterexample :=
  let val (c : String) : Nat := ((model.lookup c).getD 0).toNat
  let opt (c : Option String) : Nat := (c.map val).getD 0
  let entry (p : Nat) (keys : List Nat) : Replay.Place :=
    .entry (innerSlot p keys.dropLast) (keys.getLastD 0)
  let outerKeys := q.storage.flatMap fun
    | (.entry _ keys, _) => (keys.map val).dropLast
    | _ => []
  let cx : Counterexample :=
    { caller := ⟨opt q.caller % AccountAddress.size, Nat.mod_lt _ (by decide)⟩
      value := .ofNat (opt q.value)
      args := q.args.map opt
      storage := q.storage.map fun (p, w) => match p with
        | .slot n => (.slot n, val w)
        | .entry p keys => (entry p (keys.map val), val w)
        | .member p key i => (.member p (val key) i, val w)
      witnesses := q.witnesses.map val ++ outerKeys
      ghosts := q.ghosts.map fun c => ((c.bind fun c => model.lookup c).getD 0)
      calldata := unmatchedCalldata (opt q.calldataSize) (opt q.selector)
      self := match q.self with
        | some c => ⟨val c % AccountAddress.size, Nat.mod_lt _ (by decide)⟩
        | none => Ratsol.Yul.contractAddr
      immutables := q.immutables.map fun (n, c) => (n, val c) }
  q.sums.foldl (init := cx) fun cx (p, c) => fillSum cx p (val c)

end Ratsol.Verify
