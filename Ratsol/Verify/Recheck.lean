import Ratsol.Axioms

/-!
# What the generated file proved, checked without the solver's library

`lean` loads cvc5's native code to check the generated file, and that code can do anything in the
process: declare another theorem under the expected name, or print any message. `leanchecker`
replays the declarations of the resulting `.olean` through the kernel in another process, but does
not know which theorem is expected, does not look at axioms, and passes over `unsafe` and `partial`
declarations.

`compare` closes that gap. It reads two modules: the one that was proved, and the one with the same
statements and no proofs, which `lean` wrote without the library (`Ratsol.Verify.statementSource`).
It accepts the first if

- both import the same modules, and the first declares nothing that these declare already;
- it has each expected theorem, as a theorem, with the same type;
- each definition of the module that the type depends on is the same in both;
- everything the theorem and its proof depend on is safe, and the axioms among it are in
  `Ratsol.allowedAxioms`;
- every expression of the proved module carries the cached data that its shape gives: the range of
  its loose bound variables, and the flags for free variables, metavariables and universe
  parameters, on the expression and on each universe level inside it (`checkConstants`).

Of the first module only the imports and the constants are read, never the entries of environment
extensions, which can hold code that Lean runs on import. That the proofs are right is left to
`leanchecker`, which must read the same file.

The last check matters because the kernel trusts that data. An `.olean` stores, in every expression,
the range of its loose bound variables; the kernel's `instantiate` skips a subterm whose stored range
is below the substitution's depth (`src/kernel/instantiate.cpp` in Lean 4.37.1). A file whose stored
range is too small could therefore keep a bound variable from being substituted, and `leanchecker`
reads that stored value. The flags work the same way: a cleared universe-parameter flag, on an
expression or a level, would keep a parameter from being substituted. No safe Lean code builds an
expression with data that its shape does not give, so an honest file always passes; only a crafted
file can differ. Recomputing the range and the flags from the shape, bottom up, and comparing them
to the stored data refuses any difference. The hash is not checked: a wrong hash only makes an
equality test answer that two equal expressions differ, which can make a check fail but never wrongly
succeed, so it cannot let an unsound proof pass.

This protects against a wrong result of the process that loaded the library. It does not protect
against code that changes Lean, Ratsol or `ratsol-core` on disk.
-/

namespace Ratsol.Verify.Recheck

open Lean

/-- The constants a module declares, by name. -/
abbrev Constants := Std.HashMap Name ConstantInfo

/-- The data that an expression caches and the kernel trusts: the range of its loose bound variables
    (one more than the largest de Bruijn index that is not bound inside it), and whether it contains
    a free variable, an expression metavariable, a level metavariable, or a level parameter. The
    expression's shape determines them all, and `Facts.of` recomputes them from it. -/
structure Facts where
  range : Nat
  hasFVar : Bool
  hasExprMVar : Bool
  hasLevelMVar : Bool
  hasLevelParam : Bool
  deriving BEq, Inhabited

/-- Whether a universe level contains a metavariable, and whether it contains a parameter, from its
    shape. The kernel trusts both: `instantiate` and `getUndefParam` leave a level unchanged when the
    matching flag is clear (`src/kernel/level.cpp` in Lean 4.37.1), so a flag cleared by hand would
    stop a parameter or a metavariable from being substituted. -/
def levelFacts : Level → Bool × Bool
  | .zero => (false, false)
  | .succ a => levelFacts a
  | .max a b | .imax a b => let (m₁, p₁) := levelFacts a; let (m₂, p₂) := levelFacts b; (m₁ || m₂, p₁ || p₂)
  | .param _ => (false, true)
  | .mvar _ => (true, false)

/-- A leaf's facts: no loose bound variable, and the flags as given. -/
def Facts.leaf (hasFVar hasExprMVar hasLevelMVar hasLevelParam : Bool) : Facts :=
  { range := 0, hasFVar, hasExprMVar, hasLevelMVar, hasLevelParam }

/-- Combines the facts of two parts: the larger range, and the flags of either. -/
def Facts.merge (a b : Facts) : Facts :=
  { range := max a.range b.range, hasFVar := a.hasFVar || b.hasFVar, hasExprMVar := a.hasExprMVar || b.hasExprMVar,
    hasLevelMVar := a.hasLevelMVar || b.hasLevelMVar, hasLevelParam := a.hasLevelParam || b.hasLevelParam }

/-- The facts of an application or a projection: the flags of the parts, and for the range the
    largest, since a child's loose bound variables stay loose in the parent. -/
def Facts.node (parts : List Facts) : Facts :=
  parts.foldl .merge (.leaf false false false false)

/-- The facts of a binder over `body`, whose other parts (a domain, and a value for `let`) are
    `others`: the flags of all the parts, and for the range the largest, but the body's range less
    one, since its outermost bound variable is the one this binder binds. -/
def Facts.binder (body : Facts) (others : List Facts) : Facts :=
  Facts.node ({ body with range := body.range - 1 } :: others)

/-- The facts a list of universe levels gives: no range, the metavariable and parameter flags ored. -/
def Facts.ofLevels (us : List Level) : Facts :=
  us.foldl (init := .leaf false false false false) fun a u =>
    let (m, p) := levelFacts u
    { a with hasLevelMVar := a.hasLevelMVar || m, hasLevelParam := a.hasLevelParam || p }

/-- The facts that `e`'s shape gives. Not memoized: for small expressions and the tests. -/
partial def Facts.of (e : Expr) : Facts :=
  match e with
  | .bvar i => { range := i + 1, hasFVar := false, hasExprMVar := false, hasLevelMVar := false, hasLevelParam := false }
  | .fvar _ => .leaf true false false false
  | .mvar _ => .leaf false true false false
  | .sort u => .ofLevels [u]
  | .const _ us => .ofLevels us
  | .lit _ => .leaf false false false false
  | .mdata _ b => .of b
  | .proj _ _ b => .of b
  | .app f a => .node [.of f, .of a]
  | .lam _ t b _ => .binder (.of b) [.of t]
  | .forallE _ t b _ => .binder (.of b) [.of t]
  | .letE _ t v b _ => .binder (.of b) [.of t, .of v]

/-- `e`'s cached data, as the kernel reads it. -/
def Facts.cached (e : Expr) : Facts :=
  { range := e.looseBVarRange, hasFVar := e.hasFVar, hasExprMVar := e.hasExprMVar,
    hasLevelMVar := e.hasLevelMVar, hasLevelParam := e.hasLevelParam }

/-- Checks that the level's own cached metavariable and parameter flags are what its shape gives,
    and those of the levels inside it, visiting each shared level once. Returns the pair. -/
unsafe def checkLevel (seen : IO.Ref (Std.HashSet USize)) (l : Level) : IO (Bool × Bool) := do
  let addr := ptrAddrUnsafe l
  if (← seen.get).contains addr then return (l.hasMVar, l.hasParam)
  let r ← match l with
    | .zero | .param _ | .mvar _ => pure (levelFacts l)
    | .succ a => checkLevel seen a
    | .max a b | .imax a b => do
      let (m₁, p₁) ← checkLevel seen a
      let (m₂, p₂) ← checkLevel seen b
      pure (m₁ || m₂, p₁ || p₂)
  if r != (l.hasMVar, l.hasParam) then
    throw <| .userError "a universe level carries a cached flag (for a metavariable or a parameter) that its shape does not give"
  seen.modify (·.insert addr)
  return r

/-- Recomputes the facts of `e` from its shape and throws if any subterm's cached data is not what its
    shape gives. Each shared subterm is visited once: a verified node goes into `seenE`, and the next
    time it is met its own cached data, now known right, is read instead of descending into it again.
    The caches hold only pointers, so they add little to the memory of reading the file. -/
unsafe def checkFacts (seenE seenL : IO.Ref (Std.HashSet USize)) (e : Expr) : IO Facts := do
  let addr := ptrAddrUnsafe e
  if (← seenE.get).contains addr then return Facts.cached e
  let f ← match e with
    | .bvar _ | .fvar _ | .mvar _ | .lit _ => pure (.of e)
    | .sort u => do let (m, p) ← checkLevel seenL u; pure (.leaf false false m p)
    | .const _ us => do
      let mut acc := Facts.leaf false false false false
      for u in us do
        let (m, p) ← checkLevel seenL u
        acc := { acc with hasLevelMVar := acc.hasLevelMVar || m, hasLevelParam := acc.hasLevelParam || p }
      pure acc
    | .mdata _ b | .proj _ _ b => checkFacts seenE seenL b
    | .app g a => do let x ← checkFacts seenE seenL g; let y ← checkFacts seenE seenL a; pure (.node [x, y])
    | .lam _ t b _ | .forallE _ t b _ => do
      let x ← checkFacts seenE seenL t; let y ← checkFacts seenE seenL b; pure (.binder y [x])
    | .letE _ t v b _ => do
      let x ← checkFacts seenE seenL t; let y ← checkFacts seenE seenL v; let z ← checkFacts seenE seenL b
      pure (.binder z [x, y])
  if f != Facts.cached e then
    throw <| .userError "an expression carries cached data (its range of loose bound variables, or a flag \
      for a free variable, a metavariable or a universe parameter) that its shape does not give"
  seenE.modify (·.insert addr)
  return f

/-- Checks the cached data of every expression of each constant's type and value. The two caches,
    one for expressions and one for levels, serve all of them, so a subterm that several constants
    share is visited once.

    The kernel trusts this data. An `.olean` stores, in every expression, the range of its loose
    bound variables; `instantiate` skips a subterm whose stored range is below the substitution's
    depth (`src/kernel/instantiate.cpp` in Lean 4.37.1), so a file whose stored range is too small
    could keep a bound variable from being substituted. The flags guide the kernel the same way: a
    cleared level-parameter flag would stop a universe parameter from being substituted
    (`instantiate_lparams` in the same file), on the expression and on each level inside it. No safe
    Lean code builds an expression whose data its shape does not give, so an honest file always
    passes; only a crafted one can differ.

    The cached hash is not checked. A wrong hash only makes an equality test answer that two equal
    expressions differ, which can make a check fail but never wrongly succeed, so it cannot let an
    unsound proof pass. -/
unsafe def checkConstants (constants : Array ConstantInfo) : IO Unit := do
  let seenE ← IO.mkRef {}
  let seenL ← IO.mkRef {}
  for c in constants do
    discard <| checkFacts seenE seenL c.type
    if let some value := c.value? (allowOpaque := true) then discard <| checkFacts seenE seenL value

/-- The imports and the constants of the module in `file`. -/
unsafe def readModule (file : System.FilePath) : IO (Array Import × Constants) := do
  let (data, _) ← readModuleData file
  if data.isModule then throw <| .userError "the file is in the module system"
  let constants : Constants := data.constants.foldl (init := {}) fun m c => m.insert c.name c
  if constants.size != data.constants.size || data.constNames != data.constants.map (·.name) then
    throw <| .userError "the file's list of names is not that of its constants"
  return (data.imports, constants)

/-- `start` and every constant it depends on, by `find`. The value of `start` itself, a theorem's
    proof, counts only if `proof` is set. -/
def dependencies (find : Name → Option ConstantInfo) (start : Name) (proof : Bool) :
    Except String (Array ConstantInfo) := do
  let mut seen : NameHashSet := {}
  let mut todo := #[start]
  let mut found := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some c := find name | throw s!"there is no constant {name}"
    found := found.push c
    todo := todo ++ c.type.getUsedConstants
    if proof || name != start then
      if let some value := c.value? (allowOpaque := true) then
        todo := todo ++ value.getUsedConstants
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
  return found

/-- Two theorems with the same statement, or the same definition twice. -/
def sameConstant (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type &&
    match a, b with
    | .thmInfo _, .thmInfo _ => true
    | .defnInfo x, .defnInfo y => x.value == y.value && x.safety == y.safety
    | _, _ => false

/-- Why the module in `proved` does not prove `theorems` as the one in `expected` states them; `none`
    if it does. -/
unsafe def compare (proved expected : System.FilePath) (theorems : List Name) :
    IO (Option String) := do
  let (provedImports, provedConstants) ← readModule proved
  let (imports, constants) ← readModule expected
  if provedImports != imports then return some "it imports other modules"
  let env ← importModules imports {} (loadExts := false)
  for name in provedConstants.keys do
    if env.contains name then return some s!"it declares {name} again"
  let findIn (own : Constants) (name : Name) := own[name]? <|> env.find? name
  for name in theorems do
    let some thm := provedConstants[name]? | return some s!"it does not declare {name}"
    unless thm matches .thmInfo _ do return some s!"{name} is not a theorem"
    for c in ← IO.ofExcept (dependencies (findIn constants) name false) do
      if constants.contains c.name then
        let some own := provedConstants[c.name]? | return some s!"it does not declare {c.name}"
        unless sameConstant own c do return some s!"{c.name} is not the expected one"
    for c in ← IO.ofExcept (dependencies (findIn provedConstants) name true) do
      if c.isUnsafe || c.isPartial then return some s!"{name} depends on {c.name}, which is unsafe"
      if c matches .axiomInfo _ then
        unless Ratsol.allowedAxioms.contains c.name do
          return some s!"{name} depends on the axiom {c.name}"
  try checkConstants provedConstants.values.toArray
  catch e => return some (toString e)
  return none

/-- `ratsol-core recheck <proved.olean> <expected.olean> <theorem>...`, which `ratsol-core verify` runs
    as a process of its own: exits with 0 if `compare` accepts the first file, and prints why not
    otherwise. -/
unsafe def main (args : List String) : IO UInt32 := do
  let proved :: expected :: theorem₁ :: theorems := args
    | IO.eprintln "usage: ratsol-core recheck <proved.olean> <expected.olean> <theorem>..."; return 2
  try
    initSearchPath (← findSysroot)
    match ← compare proved expected ((theorem₁ :: theorems).map String.toName) with
    | none => return 0
    | some reason => IO.println reason; return 1
  catch e => IO.println s!"{e}"; return 1

end Ratsol.Verify.Recheck
