import Ratsol.Yul.Lower

/-!
# Which calldata the runtime code of a function reads

A theorem about a function is about calldata that is exactly its selector and its encoded arguments. A
caller may send more bytes, so the theorem says something about every call only if the code never looks at
them. The code `solc` writes for a function's parameters does not. But inline assembly can make Solidity
code read calldata anywhere, without a builtin that reads calldata in the source: it can set a calldata
variable, or put a function into a function pointer of another type, so that a number is taken for a
pointer into calldata.

`outsideArguments` therefore looks at the Yul. It runs the code on sets of values instead of values, for
calldata that starts with the function's selector and has at least its arguments, and it fails unless

- every read of calldata is at a position that is known, and ends before the arguments do;
- every use of the length of the calldata comes out the same for each length from that of the arguments on.

Then the code does the same whatever follows the arguments. The code need not be proved to
end or to take a branch: a branch that the values do not decide is looked at both ways.

What it does not follow is unknown: memory, storage, arguments, and the variables a loop assigns to. A
contract that reads calldata at an unknown position is refused even if the position is always right.
-/

namespace Ratsol.Verify.Calldata

open Ratsol.Yul

/-- What is known about a word. -/
inductive Val where
  /-- It is one of these. -/
  | known (values : List Nat)
  /-- It is the length of the calldata plus `k`, modulo `2 ^ 256`. -/
  | size (k : Int)
  /-- It is the first word of the calldata: the selector, and 28 bytes that may lie after the arguments. -/
  | first
  /-- It may be any word, but it does not depend on what follows the arguments. -/
  | unknown
  deriving BEq, Repr

/-- The values of the variables in scope. -/
abbrev Env := List (String × Val)

structure Function where
  params : List String
  rets : List String
  body : List Cst.Stmt

/-- What does not change while a function's code is looked at. -/
structure Context where
  functions : List (String × Function)
  selector : Nat
  /-- The length of the selector and the arguments, in bytes. -/
  length : Nat
  /-- The calls that are being looked at. -/
  calls : List (String × List Val) := []
  /-- The variables that a loop around the code assigns to. -/
  loopVars : List String := []

structure Seen where
  /-- The calls looked at already, with the values they return; `none` for one that does not return. -/
  results : List ((String × List Val) × Option (List Val)) := []
  /-- The calls that were taken to return `unknown` values while they were being looked at. -/
  assumed : List (String × List Val) := []

abbrev M := ReaderT Context (StateT Seen (Except String))

/-- Calldata is shorter than this: a longer one costs more gas than a block has. The theorems have a bound
    too (`Ratsol.Spec`). -/
def maxLength : Nat := 2 ^ 64

/-- More values than this for one word count as unknown. -/
def maxValues : Nat := 64

def word (n : Nat) : Nat := n % 2 ^ 256

/-- The number that a word stands for in a signed comparison. -/
def signed (n : Nat) : Int := if n < 2 ^ 255 then n else (n : Int) - 2 ^ 256

def knownOf (values : List Nat) : Val :=
  let values := values.eraseDups
  if values.length ≤ maxValues then .known values else .unknown

def ofBool (b : Bool) : Nat := if b then 1 else 0

def dependsOnLength {α : Type} : M α := throw "depends on the length of the calldata"

/-- A value for a use that does not look at how it was made: fails if it depends on what follows the
    arguments. -/
def settle (v : Val) : M Val := do
  match v with
  | .size _ => dependsOnLength
  | .first =>
    if 32 ≤ (← read).length then return .unknown
    throw "reads the first 32 bytes of the calldata"
  | v => return v

/-- What is known about a word that is `a` on one path and `b` on another. -/
def join (a b : Val) : M Val := do
  if a == b then return a
  match ← settle a, ← settle b with
  | .known xs, .known ys => return knownOf (xs ++ ys)
  | _, _ => return .unknown

/-- `join` for the variables, of which both have the same. -/
def joinEnvs (a b : Env) : M Env :=
  a.mapM fun (x, v) => do
    let some w := b.lookup x | throw s!"has a variable {x} that is not set on every path"
    return (x, ← join v w)

def joinAll : List Env → M (Option Env)
  | [] => return none
  | e :: es => return some (← es.foldlM joinEnvs e)

/-- The builtins that are computed on known words. -/
def binary : List (String × (Nat → Nat → Nat)) := [
  ("add", fun a b => word (a + b)), ("sub", fun a b => word (a + (2 ^ 256 - b))),
  ("mul", fun a b => word (a * b)), ("and", Nat.land), ("or", Nat.lor),
  ("shl", fun n a => if n < 256 then word (a <<< n) else 0),
  ("shr", fun n a => if n < 256 then a >>> n else 0),
  ("eq", fun a b => ofBool (a == b)), ("lt", fun a b => ofBool (a < b)),
  ("gt", fun a b => ofBool (b < a)), ("slt", fun a b => ofBool (signed a < signed b)),
  ("sgt", fun a b => ofBool (signed b < signed a))]

def comparisons : List String := ["eq", "lt", "gt", "slt", "sgt", "iszero"]

/-- A comparison of `size k` with the word `n`, if it is the same for every length of the calldata. -/
def comparison (f : String) (k : Int) (n : Nat) : M Val := do
  let least := (← read).length + k
  let most := maxLength + k
  let isSigned := f == "slt" || f == "sgt"
  -- without a sign, a negative number is a large one
  if !isSigned && least < 0 then dependsOnLength
  let n : Int := if isSigned then signed n else n
  let decide (always never : Bool) : M Val :=
    if always then return .known [1] else if never then return .known [0] else dependsOnLength
  match f with
  | "lt" | "slt" => decide (most < n) (n ≤ least)
  | "gt" | "sgt" => decide (n < least) (most ≤ n)
  | "eq" => decide false (most < n || n < least)
  | _ => dependsOnLength

/-- `f` with its operands the other way round. -/
def flipped : String → String
  | "lt" => "gt" | "gt" => "lt" | "slt" => "sgt" | "sgt" => "slt" | f => f

/-- `size k`, for a `k` so small that the word is not confused with another. -/
def sizeOf (k : Int) : M Val :=
  if k.natAbs < 2 ^ 64 then return .size k else dependsOnLength

/-- Fails unless the `count` bytes of calldata at `offset` are in the selector and the arguments. -/
def checkRead (offset count : Val) : M Unit := do
  if count == .known [0] then return
  let length := (← read).length
  match offset, ← settle count with
  -- past the end of the calldata: these are zeros, with which `solc` clears memory
  | .size k, _ => if k < 0 then dependsOnLength
  | .known offsets, .known counts =>
    for o in offsets do
      for n in counts do
        if n != 0 && length < o + n then throw s!"reads calldata at byte {o}, after its arguments"
  | .known _, _ => throw "copies calldata of a length that is not known"
  | _, _ => throw "reads calldata at a position that is not known"

/-- The value of a builtin. -/
def builtin (f : String) (args : List Val) : M Val := do
  let selector := (← read).selector
  match f, args with
  | "calldatasize", [] => return .size 0
  | "calldataload", [.known [0]] => return .first
  | "calldataload", [.size _] => dependsOnLength
  | "calldataload", [offset] => checkRead offset (.known [32]); return .unknown
  | "calldatacopy", [target, offset, count] =>
    let _ ← settle target
    checkRead offset count
    return .unknown
  | "pop", [_] => return .unknown
  -- the selector, as `solc` reads it: shifted down, or in place for `msg.sig`
  | "shr", [.known [n], .first] =>
    if 224 ≤ n && n < 256 then return .known [selector >>> (n - 224)]
  | "and", [.first, .known [mask]] | "and", [.known [mask], .first] =>
    if mask % 2 ^ 224 == 0 then return .known [Nat.land (selector <<< 224) mask]
  | "add", [.size k, .known [n]] | "add", [.known [n], .size k] => return ← sizeOf (k + signed n)
  | "sub", [.size k, .known [n]] => return ← sizeOf (k - signed n)
  | "iszero", [.size k] => return ← comparison "eq" k 0
  | f, [.size k, .known [n]] => if comparisons.contains f then return ← comparison f k n
  | f, [.known [n], .size k] => if comparisons.contains f then return ← comparison (flipped f) k n
  | _, _ => pure ()
  match f, ← args.mapM settle with
  | "iszero", [.known xs] => return knownOf (xs.map fun x => ofBool (x == 0))
  | "not", [.known xs] => return knownOf (xs.map fun x => 2 ^ 256 - 1 - x)
  | f, [.known xs, .known ys] =>
    if let some op := binary.lookup f then
      return knownOf (xs.flatMap fun x => ys.map (op x))
  | _, _ => pure ()
  return if comparisons.contains f then .known [0, 1] else .unknown

/-- The builtins that end the call. -/
def ends : List String := ["return", "revert", "stop", "invalid", "selfdestruct"]

/-- The variables that a statement assigns to, without those of functions defined in it. -/
partial def assigned : Cst.Stmt → List String
  | .assign xs _ => xs
  | .block b | .ifStmt _ b => b.flatMap assigned
  | .switchStmt _ cs d => (cs.flatMap fun (_, b) => b.flatMap assigned) ++ (d.getD []).flatMap assigned
  | .forLoop i _ p b => (i ++ p ++ b).flatMap assigned
  | _ => []

/-- The functions defined in a statement. -/
partial def functionsIn : Cst.Stmt → List (String × Function)
  | .funDef f params rets b => (f, ⟨params, rets, b⟩) :: b.flatMap functionsIn
  | .block b | .ifStmt _ b => b.flatMap functionsIn
  | .switchStmt _ cs d => (cs.flatMap fun (_, b) => b.flatMap functionsIn) ++ (d.getD []).flatMap functionsIn
  | .forLoop i _ p b => (i ++ p ++ b).flatMap functionsIn
  | _ => []

/-- How a piece of code ends: with the variables' values where it goes on after it, if it does, and at
    each `leave`. -/
structure Outcome where
  next : Option Env
  leaves : List Env := []

mutual
/-- The values of an expression; `none` if the call ends in it. Yul evaluates arguments from the last to the
    first, so those before one that ends the call do not run, and those after it do. -/
partial def eval (env : Env) : Cst.Expr → M (Option (List Val))
  | .lit l => return some [match Lower.literalValue l with
    | .ok n => .known [n]
    | .error _ => .unknown]
  | .var x => do
    let some v := env.lookup x | throw s!"has a variable {x} that is not declared"
    return some [v]
  | .call f args => do
    let mut values := []
    for a in args.reverse do
      match ← eval env a with
      | none => return none
      | some [v] => values := v :: values
      | some _ => throw s!"has an argument of {f} that is not one value"
    match (← read).functions.lookup f with
    | some g => call f g values
    | none =>
      let v ← builtin f values
      return if ends.contains f then none else some [v]

/-- The values that the function `g`, named `f`, returns; `none` if it does not. If the function is
    being looked at already, its arguments count as unknown, and so does what it returns. Then it may
    not return a value that depends on the length of the calldata. -/
partial def call (f : String) (g : Function) (args : List Val) : M (Option (List Val)) := do
  let context ← read
  let recursive := context.calls.any (·.1 == f)
  let args ← if recursive then args.mapM fun a => do let _ ← settle a; return .unknown else pure args
  let key := (f, args)
  if context.calls.contains key then
    modify fun s => { s with assumed := key :: s.assumed }
    return some (g.rets.map fun _ => .unknown)
  if let some r := (← get).results.lookup key then return r
  unless args.length == g.params.length do throw s!"calls {f} with {args.length} arguments"
  let env := g.params.zip args ++ g.rets.map (·, .known [0])
  let result ← withReader ({ · with calls := key :: context.calls, loopVars := [] }) do
    let o ← execBlock env g.body
    (← joinAll (o.next.toList ++ o.leaves)).mapM fun env => g.rets.mapM fun x => do
      let some v := env.lookup x | throw s!"has a variable {x} that is not declared"
      return v
  if (← get).assumed.contains key then
    for v in result.getD [] do let _ ← settle v
  modify fun s => { s with results := (key, result) :: s.results }
  return result

/-- Runs statements in a scope of their own. -/
partial def execBlock (env : Env) (b : List Cst.Stmt) : M Outcome := do
  let o ← exec env b
  let inScope (e : Env) : Env := e.filter fun (x, _) => env.any (·.1 == x)
  return { next := o.next.map inScope, leaves := o.leaves.map inScope }

/-- Runs statements one after the other. -/
partial def exec (env : Env) : List Cst.Stmt → M Outcome
  | [] => return { next := some env }
  | s :: ss => do
    let o ← execStmt env s
    match o.next with
    | none => return o
    | some env =>
      let rest ← exec env ss
      return { rest with leaves := o.leaves ++ rest.leaves }

/-- Runs each of `bodies`, of which any may be the one that runs. -/
partial def execAny (env : Env) (bodies : List (List Cst.Stmt)) : M Outcome := do
  let os ← bodies.mapM (execBlock env)
  return { next := ← joinAll (os.filterMap (·.next)), leaves := os.flatMap (·.leaves) }

partial def execStmt (env : Env) : Cst.Stmt → M Outcome
  | .block b => execBlock env b
  | .funDef .. => return { next := some env }
  | .letDecl xs none => return { next := some (xs.map (·, .known [0]) ++ env) }
  | .letDecl xs (some e) => do
    let some vs ← eval env e | return { next := none }
    unless vs.length == xs.length do throw "declares variables without a value for each"
    return { next := some (xs.zip vs ++ env) }
  | .assign xs e => do
    let some vs ← eval env e | return { next := none }
    unless vs.length == xs.length do throw "assigns to variables without a value for each"
    let new := xs.zip vs
    for (x, v) in new do
      if (← read).loopVars.contains x then let _ ← settle v
    return { next := some (env.map fun (x, v) => (x, (new.lookup x).getD v)) }
  | .exprStmt e => return { next := (← eval env e).map fun _ => env }
  | .ifStmt c b => do
    let some [c] ← eval env c | return { next := none }
    match ← settle c with
    | .known cs => execAny env ((if cs.any (· != 0) then [b] else []) ++ if cs.contains 0 then [[]] else [])
    | _ => execAny env [b, []]
  | .switchStmt e cs d => do
    let some [v] ← eval env e | return { next := none }
    let cases ← cs.mapM fun (l, b) => return (← Lower.literalValue l, b)
    match ← settle v with
    | .known vs =>
      let taken := cases.filter fun (n, _) => vs.contains n
      let other := vs.any fun v => !cases.any (·.1 == v)
      execAny env (taken.map (·.2) ++ if other then [d.getD []] else [])
    | _ => execAny env (cases.map (·.2) ++ [d.getD []])
  | .forLoop i c p b => do
    let start ← exec env i
    let some inside := start.next | return start
    -- before each round, what the loop assigns to may be anything
    let vars := (p ++ b).flatMap assigned
    let inside ← inside.mapM fun (x, v) => do
      if vars.contains x then let _ ← settle v; return (x, .unknown) else return (x, v)
    let leaves ← withReader (fun context => { context with loopVars := vars ++ context.loopVars }) do
      let some [c] ← eval inside c | return []
      let _ ← settle c
      let body ← execBlock inside b
      let post ← execBlock inside p
      return body.leaves ++ post.leaves
    let inScope (e : Env) : Env := e.filter fun (x, _) => env.any (·.1 == x)
    return { next := some (inScope inside), leaves := (start.leaves ++ leaves).map inScope }
  | .leaveStmt => return { next := none, leaves := [env] }
  -- the values after a loop, and before its next round, do not depend on where its body ended
  | .breakStmt | .continueStmt => return { next := none }
end

/-- How the runtime code `runtime` depends on more of the calldata than the selector and the arguments of a
    function, for a call of the function with this selector and `words` words of arguments; `none` if
    it does not. The names of the functions in the code must be different, which `Ratsol.Yul.readRuntime`
    checks. -/
def outsideArguments (runtime : List Cst.Stmt) (selector words : Nat) : Option String :=
  let context : Context :=
    { functions := runtime.flatMap functionsIn, selector, length := 4 + 32 * words }
  match (execBlock [] runtime).run context |>.run {} with
  | .ok _ => none
  | .error e => some e

end Ratsol.Verify.Calldata
