import Ratsol.Verify.Calldata

/-!
# Memory that no gas pays for

On the EVM, memory costs gas up to the highest byte in use: `3 * w + w * w / 512` for `w` words of 32 bytes.
An access far enough out fails whatever gas the call has. The semantics does not model gas, so there the
call goes on, and a function that always fails on chain could be `PROVED` to revert only in other cases, or
`DISPROVED` for a specification that says it reverts.

`farAccesses` finds the accesses that are known to end after `limit`, in the Yul. It runs the code on sets of
values, as `Ratsol.Verify.Calldata` does, but the other way round: there, what is not known is refused; here, it
is let through. An address may depend on a parameter, or come from memory, storage or a hash, and nearly all
code has such addresses. So this finds no more than addresses and lengths that the code itself makes
far: by a number, arithmetic on numbers, a variable, a function, or one of two branches.

An access of 0 bytes costs nothing at any address, so it is not one of them. The length counts as well as the
address, and their sum is not cut off at `2 ^ 256`: the EVM fails there too.
-/

namespace Ratsol.Verify.Memory

open Ratsol.Yul
open Calldata (Function functionsIn assigned ends word signed ofBool)

/-- The bytes of memory that a call may use: 1 GiB. Using the byte after them costs more than `2 ^ 41` gas
    (`2 ^ 25` words, squared, over 512), about 2.2 million million. A block of Ethereum has some tens of
    millions, and no chain with Yul from `solc` has blocks that come near it. Less memory than this can be too
    much for a block as well; how much depends on the chain. Addresses that `solc` or usual assembly make are
    far below it, and those made by mistake, such as a hash or a shifted number, far above. -/
def limit : Nat := 2 ^ 30

/-- The words from `lo` to `hi`. -/
structure Range where
  lo : Nat
  hi : Nat
  deriving BEq, Repr

def Range.isOne (r : Range) : Bool := r.lo == r.hi

/-- What a word may be: in one of these ranges. Each comes from a path through the code, so a value that
    only one branch gives is kept apart from what the others give. -/
abbrev Val := List Range

def one (n : Nat) : Val := [⟨n, n⟩]
def upTo (n : Nat) : Val := [⟨0, n⟩]
def unknown : Val := upTo (2 ^ 256 - 1)

/-- More ranges than this for one word are taken together: those that start after `limit`, and the others. -/
def maxRanges : Nat := 64

def ofRanges (rs : List Range) : Val :=
  let rs := rs.eraseDups
  if rs.length ≤ maxRanges then rs
  else
    let (far, near) := rs.partition (limit < ·.lo)
    [near, far].filterMap fun
      | [] => none
      | r :: rs => some (rs.foldl (init := r) fun a b => ⟨min a.lo b.lo, max a.hi b.hi⟩)

def Val.mayBe (v : Val) (n : Nat) : Bool := v.any fun r => r.lo ≤ n && n ≤ r.hi
def Val.mayBeOther (v : Val) (ns : List Nat) : Bool := v.any fun r => !r.isOne || !ns.contains r.lo

/-! ## Builtins -/

/-- `a ^ n` modulo `2 ^ 256`. -/
def power (a n : Nat) : Nat :=
  (List.range 256).foldr (init := 1) fun i r =>
    let r := word (r * r)
    if n.testBit i then word (r * a) else r

def ofSigned (i : Int) : Nat := (i % 2 ^ 256).toNat

/-- The builtins of two words that are computed on known ones. -/
def binary : List (String × (Nat → Nat → Nat)) := Calldata.binary ++ [
  ("div", (· / ·)), ("mod", fun a b => if b == 0 then 0 else a % b), ("xor", Nat.xor), ("exp", power),
  ("sdiv", fun a b => ofSigned ((signed a).tdiv (signed b))),
  ("smod", fun a b => if b == 0 then 0 else ofSigned ((signed a).tmod (signed b))),
  ("sar", fun n a => ofSigned (signed a >>> min n 256)),
  ("byte", fun i a => if i < 32 then a >>> (8 * (31 - i)) % 256 else 0),
  ("signextend", fun i a =>
    if i < 31 then
      let bits := 8 * (i + 1)
      let low := a % 2 ^ bits
      if low.testBit (bits - 1) then low + (2 ^ 256 - 2 ^ bits) else low
    else a)]

/-- A builtin of two words in the given ranges. -/
def onRanges (f : String) (a b : Range) : Val :=
  let all := 2 ^ 256
  let within (lo hi : Nat) : Val := if hi < all then [⟨lo, hi⟩] else unknown
  -- the smallest number of the form 11...1 that is not below `n`
  let ones (n : Nat) : Nat := if n == 0 then 0 else 2 ^ (n.log2 + 1) - 1
  let less (a b : Range) : Val := if a.hi < b.lo then one 1 else if b.hi ≤ a.lo then one 0 else one 0 ++ one 1
  if a.isOne && b.isOne then
    match binary.lookup f with
    | some op => one (op a.lo b.lo)
    | none => unknown
  else match f with
  | "add" =>
    if all ≤ a.lo + b.lo then [⟨a.lo + b.lo - all, a.hi + b.hi - all⟩] else within (a.lo + b.lo) (a.hi + b.hi)
  | "sub" =>
    if b.hi ≤ a.lo then [⟨a.lo - b.hi, a.hi - b.lo⟩]
    else if a.hi < b.lo then [⟨all + a.lo - b.hi, all + a.hi - b.lo⟩]
    else unknown
  | "mul" => within (a.lo * b.lo) (a.hi * b.hi)
  | "div" => if b.lo == 0 then upTo a.hi else [⟨a.lo / b.hi, a.hi / b.lo⟩]
  | "mod" => upTo (min a.hi b.hi)
  | "and" => upTo (min a.hi b.hi)
  | "or" => [⟨max a.lo b.lo, ones (max a.hi b.hi)⟩]
  | "xor" => upTo (ones (max a.hi b.hi))
  | "shl" => if a.isOne && a.lo < 256 then within (b.lo <<< a.lo) (b.hi <<< a.lo) else unknown
  | "shr" => if a.hi < 256 then [⟨b.lo >>> a.hi, b.hi >>> a.lo⟩] else upTo b.hi
  | "byte" => upTo 255
  | "lt" => less a b
  | "gt" => less b a
  | "eq" => if a.hi < b.lo || b.hi < a.lo then one 0 else one 0 ++ one 1
  | "slt" | "sgt" => one 0 ++ one 1
  | _ => unknown

/-- The value of a builtin. -/
def builtin (f : String) (args : List Val) : Val :=
  match f, args with
  | "memoryguard", [v] => v
  | "iszero", [v] => (if v.mayBe 0 then one 1 else []) ++ if v.mayBeOther [0] then one 0 else []
  | "not", [v] => v.map fun r => ⟨2 ^ 256 - 1 - r.hi, 2 ^ 256 - 1 - r.lo⟩
  | "addmod", [[a], [b], [m]] =>
    if a.isOne && b.isOne && m.isOne then one (if m.lo == 0 then 0 else (a.lo + b.lo) % m.lo) else unknown
  | "mulmod", [[a], [b], [m]] =>
    if a.isOne && b.isOne && m.isOne then one (if m.lo == 0 then 0 else a.lo * b.lo % m.lo) else unknown
  -- no more than a block can pay for
  | "calldatasize", [] | "codesize", [] | "datasize", _ | "dataoffset", _ | "msize", [] => upTo (2 ^ 64)
  | "caller", [] | "address", [] => upTo (2 ^ 160 - 1)
  | f, [xs, ys] => ofRanges (xs.flatMap fun x => ys.flatMap (onRanges f x))
  | _, _ => unknown

/-- The places in memory that a builtin uses, each with its length. Those that `checkCode` refuses anyway
    are not here: calls of other contracts, `create`, `create2`, `extcodecopy` and `returndatacopy`. -/
def places (f : String) (args : List Val) : List (Val × Val) :=
  match f, args with
  | "mload", [p] | "mstore", [p, _] | "setimmutable", [p, _, _] => [(p, one 32)]
  | "mstore8", [p, _] => [(p, one 1)]
  | "calldatacopy", [p, _, n] | "codecopy", [p, _, n] | "datacopy", [p, _, n] => [(p, n)]
  | "mcopy", [p, q, n] => [(p, n), (q, n)]
  | f, p :: n :: _ => if ["keccak256", "return", "revert", "log0", "log1", "log2", "log3", "log4"].contains f
    then [(p, n)] else []
  | _, _ => []

/-- Whether the `n` bytes at `p`, for a value of each, are known to end after `limit`. If the length is not
    known, it counts as one byte: then only a call with the length 0 succeeds. -/
def isFar : Val × Val → Bool
  | (p, n) => p.any fun p => n.any fun n => n.hi != 0 && limit < p.lo + max n.lo 1

/-- Whether the `n` bytes at `p` are known to end before `limit`. -/
def isNear : Val × Val → Bool
  | (p, n) => p.all fun p => n.all fun n => n.hi == 0 || p.hi + n.hi ≤ limit

/-! ## Code -/

/-- The values of the variables in scope. -/
abbrev Env := List (String × Val)

/-- The value of an expression, without a look at the functions it calls. -/
partial def valueOf (env : Env) : Cst.Expr → Val
  | .lit l => match Lower.literalValue l with
    | .ok n => one n
    | .error _ => unknown
  | .var x => (env.lookup x).getD unknown
  | .call f args => builtin f (args.map (valueOf env))

partial def mentions (x : String) : Cst.Expr → Bool
  | .lit _ => false
  | .var y => x == y
  | .call _ args => args.any (mentions x)

/-- `env` where the value of `e` is one that `keep` accepts: each variable in `e` without the ranges that
    give another value. So code after `if gt(n, 100) { revert(0, 0) }` is not looked at for a larger `n`
    that an earlier branch gave it. -/
def narrow (env : Env) (e : Cst.Expr) (keep : Val → Bool) : Env :=
  env.map fun (x, v) =>
    if v.length < 2 || !mentions x e then (x, v)
    else
      let kept := v.filter fun r => keep (valueOf ((x, [r]) :: env) e)
      (x, if kept.isEmpty then v else kept)

/-- What does not change while a function's code is looked at. -/
structure Context where
  functions : List (String × Function)
  /-- The calls that are being looked at. -/
  calls : List (String × List Val) := []

/-- A function that is called inside itself more often than this has unknown arguments from there on, so that
    recursion ends. The code `solc` writes for function pointers can look like recursion. -/
def maxNested : Nat := 3

structure Seen where
  /-- The calls looked at already, with the values they return; `none` for one that does not return. -/
  results : List ((String × List Val) × Option (List Val)) := []
  /-- The builtins found to use memory after `limit`. -/
  far : List String := []

abbrev M := ReaderT Context (StateM Seen)

/-- The variables where several paths meet, of which each has the same ones. -/
def joinAll : List Env → Option Env
  | [] => none
  | e :: es => some (es.foldl (init := e) fun a b =>
      a.map fun (x, v) => (x, ofRanges (v ++ (b.lookup x).getD unknown)))

/-- How a piece of code ends: with the variables' values where it goes on after it, if it does, and at
    each `leave`. -/
structure Outcome where
  next : Option Env
  leaves : List Env := []
  deriving Inhabited

/-- The values for `xs`, unknown if their number is another: then `solc` did not write the code. -/
def bind (xs : List String) (vs : List Val) : Env :=
  if xs.length == vs.length then xs.zip vs else xs.map (·, unknown)

mutual
/-- The values of an expression; `none` if the call ends in it. Yul evaluates arguments from the last to the
    first. -/
partial def eval (env : Env) : Cst.Expr → M (Option (List Val))
  | .call f args => do
    let mut values := []
    for a in args.reverse do
      let some vs ← eval env a | return none
      values := (match vs with | [v] => v | _ => unknown) :: values
    match (← read).functions.lookup f with
    | some g => call f g values
    | none =>
      if (places f values).any isFar then
        modify fun s => if s.far.contains f then s else { s with far := s.far ++ [f] }
      return if ends.contains f then none else some [builtin f values]
  | e => return some [valueOf env e]

/-- The values that the function `g`, named `f`, returns; `none` if it does not. What the same call returns
    inside itself is unknown. -/
partial def call (f : String) (g : Function) (args : List Val) : M (Option (List Val)) := do
  let context ← read
  let args := if maxNested < context.calls.countP (·.1 == f) then args.map fun _ => unknown else args
  let key := (f, args)
  if context.calls.contains key then return some (g.rets.map fun _ => unknown)
  if let some r := (← get).results.lookup key then return r
  let o ← withReader ({ · with calls := key :: context.calls }) do
    execBlock (bind g.params args ++ g.rets.map (·, one 0)) g.body
  let result := (joinAll (o.next.toList ++ o.leaves)).map fun env =>
    g.rets.map fun x => (env.lookup x).getD unknown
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
    let some env := o.next | return o
    let rest ← exec env ss
    return { rest with leaves := o.leaves ++ rest.leaves }

/-- Runs each of `bodies`, of which any may be the one that runs, with its variables. -/
partial def execAny (bodies : List (Env × List Cst.Stmt)) : M Outcome := do
  let os ← bodies.mapM fun (env, b) => execBlock env b
  return { next := joinAll (os.filterMap (·.next)), leaves := os.flatMap (·.leaves) }

partial def execStmt (env : Env) : Cst.Stmt → M Outcome
  | .block b => execBlock env b
  | .funDef .. => return { next := some env }
  | .letDecl xs none => return { next := some (xs.map (·, one 0) ++ env) }
  | .letDecl xs (some e) => return { next := (← eval env e).map fun vs => bind xs vs ++ env }
  | .assign xs e => do
    let some vs ← eval env e | return { next := none }
    let new := bind xs vs
    return { next := some (env.map fun (x, v) => (x, (new.lookup x).getD v)) }
  | .exprStmt e => return { next := (← eval env e).map fun _ => env }
  | .ifStmt c b => do
    let some vs ← eval env c | return { next := none }
    let v := vs.headD unknown
    execAny ((if v.mayBeOther [0] then [(narrow env c (·.mayBeOther [0]), b)] else []) ++
      if v.mayBe 0 then [(narrow env c (·.mayBe 0), [])] else [])
  | .switchStmt e cs d => do
    let some vs ← eval env e | return { next := none }
    let v := vs.headD unknown
    let cases := cs.map fun (l, b) => ((Lower.literalValue l).toOption.getD 0, b)
    let others := cases.map (·.1)
    execAny ((cases.filter fun (n, _) => v.mayBe n).map (fun (n, b) => (narrow env e (·.mayBe n), b)) ++
      if v.mayBeOther others then [(narrow env e (·.mayBeOther others), d.getD [])] else [])
  | .forLoop i c p b => do
    let start ← exec env i
    let some inside := start.next | return start
    -- what the loop assigns to has its value from before in the first round, and then may be anything
    let vars := (p ++ b).flatMap assigned
    let inside := inside.map fun (x, v) => (x, if vars.contains x then ofRanges (v ++ unknown) else v)
    let some vs ← eval inside c | return { next := none, leaves := start.leaves }
    let mut leaves := []
    if (vs.headD unknown).mayBeOther [0] then
      leaves := (← execBlock inside b).leaves
      let _ ← execBlock inside p
    let inScope (e : Env) : Env := e.filter fun (x, _) => env.any (·.1 == x)
    return { next := some (inScope inside), leaves := (start.leaves ++ leaves).map inScope }
  | .leaveStmt => return { next := none, leaves := [env] }
  | .breakStmt | .continueStmt => return { next := none }
end

/-- The builtins in `code` that are known to use memory after `limit` on some path, each once. Code that no
    path reaches does not count. -/
def farAccesses (code : List Cst.Stmt) : List String :=
  ((execBlock [] code).run { functions := code.flatMap functionsIn } |>.run {}).2.far

end Ratsol.Verify.Memory
