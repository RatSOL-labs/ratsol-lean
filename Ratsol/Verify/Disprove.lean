import Ratsol.Verify.Input
import Ratsol.Verify.Model
import Ratsol.VC.Meets

/-!
# Looking for a counterexample

When the proof leaves goals open, `vc_meets` reports an SMT query for each (`Ratsol.VC.Smt.query`).
`disprove` gives the queries of each open function to `cvc5`, one after the other, reads the call a
model describes (`counterexample`) and replays it on the contract's code (`Ratsol.Replay.replay`),
until the replay finds the call in violation of the function's statement. That call is the
function's counterexample, and the result is `DISPROVED` if a function has one.

The code and the specification are read from the texts the theorem is about, exactly as the
theorem reads them, and `Ratsol.Replay.replay_violated` proves that a call the replay finds in
violation refutes the function's statement. So the solver is not trusted: a model that is no
counterexample is a call the replay does not confirm, and the search goes on with the next query.
-/

namespace Ratsol.Verify

open Lean (Json)
open Ratsol.Spec

/-- The solver to ask for counterexamples. -/
structure Solver where
  /-- The `cvc5` executable. -/
  path : System.FilePath
  /-- The time limit for one query, in milliseconds. -/
  timeLimit : Nat := 10000

/-- The queries of the goals a function's report leaves open, half by half, of those that could
    be written. -/
def openQueries (report : Json) : List VC.Smt.Query :=
  match report.getObjVal? "open" >>= (·.getArr?) with
  | .error _ => []
  | .ok halves => halves.toList.flatMap fun h =>
    match h.getObjVal? "queries" >>= (·.getArr?) with
    | .ok qs => qs.toList.filterMap fun q => (VC.Smt.Query.fromJson? q).toOption
    | .error _ => []

/-- How a call breaks the statement of `f`. -/
def describeViolation (f : FunSpec) : Replay.Violation → String
  | .notReverted => "reverts_if holds, but the call did not revert"
  | .reverted _ => "reverts_if does not hold, but the call reverted"
  | .failed => "reverts_if does not hold, but the call failed without reverting (an exception \
      other than revert)"
  | .badReturn =>
    s!"reverts_if does not hold, but the call did not return {VC.describeReturns f.returns}"
  | .ensuresFails => "reverts_if does not hold and the call returned, but ensures does not hold"
  | .wrongEvents => "reverts_if does not hold and the call returned, but it did not emit exactly the \
      events of emits"
  | .invariantBroken => "reverts_if does not hold and the call returned, but the invariant does not \
      hold after it"

/-- The storage of a counterexample as the result reports it: one word per place, the last one
    given, without the words that are 0. -/
def storageWords (cx : Replay.Counterexample) : List StorageWord :=
  let last := cx.storage.reverse.foldl (init := []) fun acc (p, w) =>
    if acc.any (·.1 == p) then acc else acc ++ [(p, w)]
  (last.reverse.filter (·.2 % 2 ^ 256 != 0)).map fun (p, w) => match p with
    | .slot n => { slot := n, word := w % 2 ^ 256 }
    | .entry m k => { slot := m, key := some k, word := w % 2 ^ 256 }
    | .member m k i => { slot := m, key := some k, offset := i, word := w % 2 ^ 256 }

/-- The half of the statement of `f` that a call breaks in the way `v`, as the report says it, in a
    specification with an invariant if `inv`. -/
def brokenHalf (f : FunSpec) (inv : Bool := false) : Replay.Violation → String
  | .notReverted => VC.Half.describe f inv .reverts
  | _ => VC.Half.describe f inv .succeeds

/-- The value of the immutable `m` in the call `cx`: the bits of its word that hold a value of its
    type. -/
def immutableValue (cx : Replay.Counterexample) (m : Ratsol.Layout.Immutable) : Nat :=
  let word := ((cx.immutables.lookup (Ratsol.Yul.Lower.immutableWord m.id)).getD 0) % 2 ^ 256
  match m.type with
  | .bool => if word = 0 then 0 else 1
  | t => t.decode word % t.bound

/-- `cx` with a word for each of the contract's `immutables` that a constructor can set: the word of
    its value, without the other bits a model may choose. -/
def withImmutables (immutables : List Ratsol.Layout.Immutable) (cx : Replay.Counterexample) :
    Replay.Counterexample :=
  { cx with immutables := immutables.map fun m =>
      (Ratsol.Yul.Lower.immutableWord m.id, m.type.encode (immutableValue cx m)) }

/-- The counterexample the result reports for the call `cx` to `f`, which breaks its statement in
    the way `v`. Its witnesses are the values a `forall` was tried on (`Counterexample.candidates`)
    that it does not show otherwise, as the caller, an argument, a key in its storage, the contract's
    address or an immutable of type `address`. `iface` says whether the contract's address is a part of
    the call, and names its immutables. -/
def reportCounterexample (f : FunSpec) (cx : Replay.Counterexample) (v : Replay.Violation)
    (inv : Bool := false) (ghosts : List String := [])
    (iface : Interface := { contract := "", vars := [], selectors := [], unselected := [] }) : Counterexample :=
  let storage := storageWords cx
  let self := if iface.ownAddress then some cx.self.val else none
  let immutables := iface.immutables.map fun m => (m.name, m.type, immutableValue cx m)
  let shown := cx.caller.val :: cx.args ++ storage.filterMap (·.key) ++ self.toList ++
    immutables.filterMap fun (_, t, v) => if t = .address then some v else none
  { requirement := brokenHalf f inv v, violation := describeViolation f v, caller := cx.caller.val,
    value := cx.value.toNat, args := (f.params.zip cx.args).map fun (p, x) => (p.name, p.type, x),
    storage, witnesses := (cx.candidates.filter (· ∉ shown)).eraseDups,
    revertData := match v with
      | .reverted d => some ("0x" ++ Sha256.hex d)
      | _ => none,
    ghosts := ghosts.zip cx.ghosts,
    calldata := match f.entry with
      | .selector _ => none
      | .receive => some "0x"
      | .fallback _ _ => some ("0x" ++ Sha256.hex cx.calldata),
    self, immutables }

/-- The values of the model the solver gives for `script`, written to `file` first: `none` if it
    gives none, or values that do not parse (the query is then skipped like one without a model).
    An error if the solver cannot be run. -/
def ask (s : Solver) (file : System.FilePath) (script : String) :
    IO (Except String (Option (List (String × Int)))) := do
  try
    IO.FS.writeFile file script
    let out ← IO.Process.output
      { cmd := s.path.toString, args := #[s!"--tlimit={s.timeLimit}", file.toString] }
    return .ok ((answer out.stdout).toOption.join)
  catch e => return .error s!"cannot run cvc5 ({s.path}) on {file}: {e}"

/-- `cx` with the keys of the entries `m[a][b]` that the specification of `f` names among its
    witnesses. The replay has to know that the slots of these entries do not collide, and it knows it
    of keys among the candidates (`Replay.NestedSlotsApart`); one that is read from storage, such as
    `owner` in `allowance[owner][spender]`, need not be one of them otherwise. -/
def withNamedKeys (c : Checked) (f : FunSpec) (cx : Replay.Counterexample) : Replay.Counterexample :=
  let keys := f.slots.apartKeys.filterMap fun k =>
    (k.value? (Replay.slotsOf c) (Replay.spanOf c) cx.candidates cx.env).map (·.toNat)
  { cx with witnesses := cx.witnesses ++ (keys.filter (· ∉ cx.candidates)).eraseDups }

/-- A counterexample to `f` from the queries of its open halves, the first the replay confirms,
    if any. The queries are written into `workDir`, as `<prefix>-<n>.smt2`. -/
def searchFunction (s : Solver) (workDir : System.FilePath) (filePrefix : String)
    (code : EvmYul.Yul.Ast.YulContract) (iface : Interface) (c : Checked) (f : FunSpec) (report : Json) :
    IO (Except String (Option Counterexample)) := do
  let mut n := 0
  for q in openQueries report do
    n := n + 1
    match ← ask s (workDir / s!"{filePrefix}-{n}.smt2") q.script with
    | .error e => return .error e
    | .ok none => pure ()
    | .ok (some model) =>
      let cx := withNamedKeys c f (withImmutables iface.immutables (counterexample q model))
      if let .violated v := Replay.replay code c f cx then
        return .ok (some (reportCounterexample f cx v c.hasInvariant (c.ghosts.map (·.1)) iface))
  return .ok none

/-- `r` with the counterexamples `found` for its functions, of `n`, by signature: `DISPROVED` if
    there is one. `stopped` says why the search stopped early, if it did; the reason ends with
    it. -/
def withCounterexamples (r : Result) (n : Nat) (found : List (String × Counterexample))
    (stopped : Option String) : Result :=
  let note := match stopped with
    | some why => s!"\n{why}"
    | none => ""
  if found.isEmpty then { r with reason := r.reason.map (· ++ note) }
  else
    let functions := r.functions.map fun fr =>
      { fr with counterexample := found.lookup fr.signature }
    let broken := found.map fun (sig, cx) => s!"{sig}: {cx.violation}"
    { r with status := .disproved, functions,
             reason := some s!"a call breaks the specification of {found.length} of {n} \
               functions: {"; ".intercalate broken}{note}" }

/-- `r`, the result of the proof of `p`, with the counterexamples the solver finds for its open
    functions, from the functions' `reports` that `vc_meets` logged: `DISPROVED` if a function has
    one. If the search cannot go on (the solver cannot be run), it stops there, and the reason says
    why; the counterexamples found before are kept. -/
def disprove (s : Solver) (workDir : System.FilePath) (p : Prepared) (reports : List Json)
    (r : Result) : IO Result := do
  let cannotStart (why : String) : Result :=
    withCounterexamples r p.functions.length [] (some s!"the search for a counterexample could \
      not start: {why}")
  let code ← match Ratsol.Yul.readRuntime p.yul with
    | .ok code => pure code
    | .error e => return cannotStart s!"the Yul does not read: {e}"
  let checked ← match checkText p.iface p.spec with
    | .ok checked => pure checked
    | .error e => return cannotStart s!"the specification does not check: {e}"
  let mut found : List (String × Counterexample) := []
  let mut stopped : Option String := none
  let mut index := 0
  for report in reports do
    index := index + 1
    let some sig := (report.getObjValAs? String "signature").toOption | continue
    let some f := checked.functions.find? (·.signature == sig) | continue
    match ← searchFunction s workDir s!"query-{index}" code p.iface checked f report with
    | .error e =>
      stopped := some s!"the search for a counterexample stopped: {e}"
      break
    | .ok none => pure ()
    | .ok (some cx) => found := found ++ [(sig, cx)]
  return withCounterexamples r p.functions.length found stopped

end Ratsol.Verify
