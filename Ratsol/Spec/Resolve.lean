import Ratsol.Abi.Event
import Ratsol.Layout.Storage
import Ratsol.Spec.Emit
import Ratsol.Spec.Parser
import Ratsol.Spec.Nested
import Ratsol.Yul.Names

/-!
# Checking a specification against the contract

`check` takes a parsed specification and the contract's interface (`Interface`: its name, its state
variables in declaration order, its structs, the selector of each function by signature, its immutables,
the events it can emit, and whether its address matters) and gives each function's
clauses their meaning, as `Formula`s (`Ratsol.Spec.Term`), or fails with the line and column of the
clause at fault.

Names. A name is, in this order of lookup, a `forall` variable, a parameter, a return value, a state
variable or an immutable. A name may be declared once: a parameter, a return value or a `forall` variable
cannot reuse the name of a state variable, an immutable, a parameter, a return value or an enclosing
`forall` variable. A state variable is placed by
`Ratsol.Layout.layout`, the rule `lake exe crossCheck` compares with `solc`'s `storageLayout`.

A struct is its members, each named by the path to it: a state variable `limits` of a struct type is
`limits.maxDebt`, `limits.keeper`, ..., and so are a parameter and a return value (`flatten`), as the ABI
encodes them one after the other. The struct itself is not a value, and its name cannot be reused. A
type is the name of a struct, `Limits`, or its full name, `Vault.Limits`, if two of them share the first.

An immutable has a value type and is read from the word its declaration names in the contract's code
(`immutableTerm`).

Types. Every expression is a number (`uintN` and `intN` values, `msg.value`, literals, arithmetic), an
address (`msg.sender`, `address(this)`, `address(0)`, `address` values), a `bytesN` or a proposition (`bool`
values, comparisons, connectives):

- `+ - *` and `< <= > >=` take numbers; `==` and `!=` take two numbers, two addresses, two `bytesN` of
  the same `N` or two propositions (then `==` is `↔`); `&& || ! ==>` take propositions; `c ? a : b`
  takes a proposition and two numbers, two addresses or two `bytesN` of the same `N`;
- `m[k]` needs a mapping state variable with `address` keys and `uint256` values, and an address `k`;
- `m[a][b]` needs a mapping state variable from `address` to such a mapping, and two addresses `a` and
  `b`, each of which is `msg.sender`, `address(this)`, `address(0)`, a parameter, a state variable, an
  immutable or a `forall` variable;
- `m[k].x` needs a mapping state variable from `address` to a struct, an address `k` and a member `x` of a
  value type, or the path to one in a struct inside the struct. These are the only mappings supported so far;
- numbers are integers, so a `uintN` and an `intN` can be added and compared;
- `type(T).max` and `type(T).min` need `T = uintN` or `T = intN`; `forall (T x) e` ranges over the values of `T`;
- every clause is a proposition.

Where. `old(e)`, `result` and the names of return values are only allowed in `ensures`, `update` and
`emits`, `result` only for a function that returns one value (`result.x` if it is a struct), and `old`
cannot be nested. Outside `old`, a state variable in `ensures`, `update` and `emits` is read after the
call; in `requires` and `reverts_if` there is only the
state before it. An immutable and `address(this)` are the same before and after the call, and may be
read anywhere. `m[a][b]` is not allowed in an invariant, and with a `forall` variable as a key it is
only allowed in `ensures` and `emits`.

Events. `emits E(e₁, ..., eₙ) if c;` needs an event `E` of the interface with `n` parameters of value
types, an expression of the parameter's kind for each (a number, an address, a `bytesN` of the same `N` or
a proposition), and a proposition `c`, all read as in `ensures`. If several events have that name and
number of parameters, the name does not say which one is meant, and the clause is an error.

Sums, ghost variables and invariants.

- `sum(m)` needs a mapping state variable `m` with `address` keys and `uint256` values; it is a
  number, read before or after the call like a state variable.
- `ghost uint256 x = n;` declares a ghost variable `x` with the value `n`, a `uint256`, at
  deployment. Its name may not be the name of a state variable or of another ghost variable, and
  parameters and `forall` variables may not reuse it. Only `uint256` ghost variables are supported; their values are
  integers like every number here, so they do not wrap around.
- A ghost variable is read only in an invariant and on the right of `update`, and there it is its
  value before the call.
- `update x = e;` in a function gives the value of the ghost variable `x` after a call of that
  function that does not revert; `e` is a number, read as in `ensures`. A ghost variable a function
  does not update keeps its value. A function updates each ghost variable at most once.
- `invariant e;` is a proposition about one state: the contract's storage and the ghost variables.
  It may read state variables, immutables, `address(this)`, `address(0)`, sums, ghost variables and `forall`
  variables, but not `msg.sender`,
  `msg.value`, parameters, `result` or `old`. The invariants combine with `∧` into `Checked.invariant`
  (`true` for none); `Ratsol.Spec.Statement` says how the theorems use it.

The specification must name the contract (`spec C`), and specify each of its functions (each
signature with a selector in the interface, public getters included) exactly once: a function that
is not in the interface, specified twice or left out is an error. So a specification that is met
says something about every function the contract's dispatcher selects. The same goes for `receive` and
`fallback`, which have blocks of their own. A function's clauses combine into one formula of each
kind: `requires` clauses with `∧`,
`reverts_if` clauses with `∨` and `ensures` clauses with `∧` (none: `true`, `false` and `true`).

If the contract has a mapping, the theorems for its specification assume that keccak256 gives
distinct slots (`Ratsol.Layout.MappingSlotsInjective n`), where `n` is the number of slots its state
variables take: `slotsHyp`. If one of them is a mapping to a struct of more than one slot, they assume
the same of the slots of its members (`Ratsol.Layout.MemberSlotsInjective`): `membersHyp`. That says nothing
about the slot of `m[a][b]`, so the theorem of a function
also assumes that the slots of the entries `m[a][b]` its clauses name do not collide: `FunSpec.slots`,
about the call's caller, arguments and storage. For an entry with a `forall` variable as a key, the
same is assumed inside the `forall`, for each value of the variable (`Ratsol.Spec.Nested`): there the
clause says nothing about a value for which the slots collide.
-/

namespace Ratsol.Spec

open Ratsol.Abi Ratsol.Layout Ratsol.Spec.Syntax
open Ratsol.Yul.Lexer (Error)

/-- What a specification is checked against: the contract's name, its state variables, in declaration
order, the selector of each of its functions, by signature, which of `receive` and `fallback` it has,
and what the theorems have to quantify over besides the call. -/
structure Interface where
  contract : String
  vars : List Decl
  selectors : List (String × Nat)
  unselected : List Unselected
  /-- The immutables. If there are any, the theorems are about any values of them. -/
  immutables : List Immutable := []
  /-- The events the contract can emit, for `emits`. -/
  events : List Event := []
  /-- Whether the theorems are about any address of the contract, and not only `contractAddr`: they
      have to be if its code, or the specification, reads `address(this)`. -/
  ownAddress : Bool := false
  /-- The structs that the types of the state variables, parameters and return values name, each after
      the ones its members name. -/
  structs : List StructDecl := []

/-- How a call reaches a function. -/
inductive Entry where
  /-- By the function's selector. -/
  | selector (n : Nat)
  /-- With empty calldata, in a contract with `receive`. -/
  | receive
  /-- With calldata that nothing else handles: that starts with none of the contract's `selectors`
      and, if the contract has `receive`, is not empty. -/
  | fallback (selectors : List Nat) (hasReceive : Bool)
  deriving DecidableEq, Repr

/-- A checked function specification. -/
structure FunSpec where
  name : String
  /-- The parameters, a struct as its members. -/
  params : List Param
  /-- The types of the return values, a struct as those of its members. -/
  returns : List SolType
  entry : Entry
  requires : Formula
  revertsIf : Formula
  ensures : Formula
  /-- The value of each ghost variable after a call that does not revert, in the order they are
      declared: `Term.ghost i` (its value before the call) for one the function does not update. -/
  updates : List Term
  /-- What the theorem assumes of keccak256 for the entries `m[a][b]` that the clauses name, about the
      storage before the call (`tt` for none). -/
  slots : Formula := .tt
  /-- The events of a call that does not revert, in order; nothing is said about them if there is no
      clause. -/
  emits : List EmitSpec := []
  /-- The function's signature, if it takes a struct: the types of `params` do not say which of them are
      in one. -/
  written : Option String := none

/-- A checked specification. -/
structure Checked where
  contract : String
  /-- `some n` if the theorems assume `MappingSlotsInjective n`. -/
  slotsHyp : Option Nat
  functions : List FunSpec
  /-- The ghost variables, with their values at deployment, in the order they are declared. -/
  ghosts : List (String × Nat)
  /-- The invariants, as one formula about the storage `post` and the ghost variables `ghosts` of an
      `Env` (`tt` for none). -/
  invariant : Formula
  /-- `Interface.ownAddress`. -/
  ownAddress : Bool := false
  /-- Whether the contract has immutables. -/
  hasImmutables : Bool := false
  /-- `some w` if the theorems also assume `MemberSlotsInjective n w`, for the `n` of `slotsHyp`: the
      contract has a mapping to a struct that takes `w` slots, and `w > 1`. -/
  membersHyp : Option Nat := none

/-- Whether the specification has an invariant. -/
def Checked.hasInvariant (c : Checked) : Bool :=
  match c.invariant with
  | .tt => false
  | _ => true

/-- The number of slots the state variables take. -/
def slotCount (vars : List Placed) : Nat := (vars.map (·.slot)).foldl max 0 + 1

/-- The entries `m[a][b]` that the clauses of a function read. -/
def FunSpec.nestedEntries (f : FunSpec) : List NestedEntry :=
  f.requires.nestedEntries true ++ f.revertsIf.nestedEntries true ++ f.ensures.nestedEntries true ++
    f.updates.flatMap (·.nestedEntries true) ++ f.emits.flatMap fun e =>
      e.cond.nestedEntries true ++ e.args.flatMap (·.value.nestedEntries true)

namespace Resolve

/-- A checked expression: a number, an address, a `bytesN` (for `N = size`) or a proposition. -/
inductive Typed where
  | num (t : Term)
  | addr (t : Term)
  | bytes (size : Nat) (t : Term)
  | prop (p : Formula)

def Typed.describe : Typed → String
  | .num _ => "a number"
  | .addr _ => "an address"
  | .bytes size _ => s!"a bytes{size}"
  | .prop _ => "a proposition"

def _root_.Ratsol.Spec.Syntax.BinOp.symbol : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .pow => "**"
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="
  | .and => "&&" | .or => "||" | .imp => "==>"

/-- Where an expression is. -/
structure Scope where
  vars : List Placed
  params : List Param
  /-- The enclosing `forall` variables, innermost first. -/
  bound : List Param
  /-- The return values of the function, which may be used where `ensures` is true. -/
  returns : List Param
  /-- Whether this is an `ensures`, `update` or `emits` clause, about the state after the call. -/
  ensures : Bool
  /-- Whether this is inside `old(...)`. -/
  old : Bool
  /-- The ghost variables, in the order they are declared. -/
  ghosts : List String
  /-- Whether the ghost variables may be read here: in an invariant or an `update`. -/
  readGhosts : Bool
  /-- Whether this is an invariant, about one state and not about a call. -/
  invariant : Bool
  /-- The number of static slots. -/
  slots : Nat
  /-- The entries `m[a][b]` that the function's clauses name with keys the call determines. -/
  entries : List NestedEntry
  immutables : List Immutable
  ownAddress : Bool
  structs : List StructDecl
  /-- The name of the function's return value, if it returns one, and that is a struct. -/
  structResult : Option String

/-- Whether `y` is the path to a member of `x`. -/
def isMemberOf (x y : String) : Bool := (x ++ ".").toList.isPrefixOf y.toList

/-- Whether `y` is `x` or the path to a member of it. -/
def named (x y : String) : Bool := y == x || isMemberOf x y

/-- The position and type of the name `x` in a list of declarations. -/
def lookup (x : String) : List Param → Option (Nat × SolType)
  | [] => none
  | p :: ps => if p.name = x then some (0, p.type) else (lookup x ps).map fun (i, t) => (i + 1, t)

/-- A value of type `t` denoted by `term`. -/
def typed (t : SolType) (term : Term) : Typed :=
  match t with
  | .address => .addr term
  | .fixedBytes size => .bytes size term
  | .bool => .prop (.isTrue term)
  | .int bits => .num (.signed bits term)
  | _ => .num term

/-- A state variable of a value type, read before the call if `old`. -/
def stateVar (old : Bool) (p : Placed) : Except String Typed :=
  match p.type with
  | .mapping _ _ => .error s!"the mapping '{p.name}' needs an index"
  | .struct _ => .error s!"'{p.name}' is a struct that the interface does not define"
  | t => .ok (typed t (if p.offset = 0 ∧ p.size = 32 then .word old p.slot else .field old p.field))

/-- The member at `m`, counted from the start of the struct, of the entry for `key` of the mapping at slot
    `p`, read before the call if `old`. -/
def memberVar (old : Bool) (p : Nat) (key : Term) (m : Placed) : Except String Typed :=
  match m.type with
  | .mapping _ _ => .error s!"'{m.name}' is a mapping inside a struct in a mapping, which is not supported"
  | .struct _ => .error s!"'{m.name}' is a struct that the interface does not define"
  | t => .ok (typed t
      (if m.offset = 0 ∧ m.size = 32 then .member old p key m.slot else .memberField old p key m.field))

/-- The immutable `m`: its whole word if its value fills it, and otherwise the bytes of the word that
    hold the value, the high ones for a `bytesN` and the low ones for the other types. A `bool` is
    true if its word is not 0, as the code reads it. -/
def immutableTerm (m : Immutable) : Term :=
  let word := Ratsol.Yul.Lower.immutableWord m.id
  match m.type with
  | .fixedBytes size =>
    if size = 32 then .immutable word else .immutableField ⟨word, 32 - size, size⟩
  | .address => .immutableField ⟨word, 0, 20⟩
  | .uint bits | .int bits =>
    if bits = 256 then .immutable word else .immutableField ⟨word, 0, bits / 8⟩
  | .bool | .mapping _ _ | .struct _ => .immutable word

/-- Whether `x` is already declared where `s` is. -/
def Scope.declares (s : Scope) (x : String) : Bool :=
  (lookup x s.bound).isSome || s.params.any (named x ·.name) || s.returns.any (named x ·.name) ||
    s.vars.any (named x ·.name) || s.ghosts.contains x || s.immutables.any (·.name == x)

/-- Why `x`, which no declaration has as its name, cannot be read: it may be a struct. -/
def Scope.unknown (s : Scope) (x : String) : String :=
  match (s.params.map (·.name) ++ s.returns.map (·.name) ++ s.vars.map (·.name)).find? (isMemberOf x) with
  | some y => s!"'{x}' is a struct: name one of its members, such as {y}"
  | none => s!"unknown name '{x}'"

/-- The state variable `x`, if there is one. A contract and its base contracts may each have a private
    variable or immutable of the same name, and the name alone does not say which one is meant. -/
def Scope.variable (s : Scope) (x : String) : Except String (Option Placed) :=
  match s.vars.filter (·.name == x), s.immutables.any (·.name == x) with
  | [], _ => .ok none
  | [p], false => .ok (some p)
  | _, _ => .error s!"'{x}' is the name of several state variables, of the contract and of the contracts \
      it inherits from"

/-- The immutable `x`, if there is one, as for `Scope.variable`. -/
def Scope.immutable (s : Scope) (x : String) : Except String (Option Immutable) :=
  match s.immutables.filter (·.name == x) with
  | [] => .ok none
  | [m] => .ok (some m)
  | _ => .error s!"'{x}' is the name of several state variables, of the contract and of the contracts \
      it inherits from"

/-- The mapping state variable `x`, for `m[k]` and `sum(m)`. -/
def Scope.mapping (s : Scope) (x : String) : Except String Placed :=
  if (lookup x s.bound).isSome || (lookup x s.params).isSome || (lookup x s.returns).isSome ||
      s.ghosts.contains x then
    .error s!"'{x}' is not a mapping"
  else do match ← s.variable x with
    | some p =>
      match p.type with
      | .mapping .address (.uint 256) => .ok p
      | .mapping .address (.mapping .address (.uint 256)) =>
        .error s!"'{p.name}' is a mapping inside a mapping: only its entries {p.name}[a][b] can be read"
      | .mapping .address (.struct _) =>
        .error s!"'{p.name}' is a mapping to a struct: only the members of its entries, {p.name}[a].x, can be read"
      | .mapping _ _ => .error s!"'{p.name}': only mappings from address to uint256 are supported"
      | _ => .error s!"'{p.name}' is not a mapping"
    | none =>
      if s.immutables.any (·.name == x) then .error s!"'{x}' is not a mapping"
      else .error (s.unknown x)

/-- The state variable `x`, a mapping to a struct, for `m[k].x`, and where the members of its values are,
    from the first slot of a value on. -/
def Scope.structMapping (s : Scope) (x : String) : Except String (Placed × List Placed) :=
  if (lookup x s.bound).isSome || (lookup x s.params).isSome || (lookup x s.returns).isSome ||
      s.ghosts.contains x then
    .error s!"'{x}' is not a mapping"
  else do match ← s.variable x with
    | some p =>
      match p.type with
      | .mapping .address (.struct name) =>
        match structLayout s.structs name with
        | some places => .ok (p, places)
        | none => .error s!"'{p.name}' has a struct that the interface does not define"
      | .mapping _ (.struct _) => .error s!"'{p.name}': only mappings from address to a struct are supported"
      | .mapping _ _ => .error s!"the entries of '{p.name}' are not structs: they have no members"
      | _ => .error s!"'{p.name}' is not a mapping"
    | none =>
      if s.immutables.any (·.name == x) then .error s!"'{x}' is not a mapping"
      else .error (s.unknown x)

/-- The mapping state variable `x`, for `m[a][b]`. -/
def Scope.nestedMapping (s : Scope) (x : String) : Except String Placed :=
  if (lookup x s.bound).isSome || (lookup x s.params).isSome || (lookup x s.returns).isSome ||
      s.ghosts.contains x then
    .error s!"'{x}' is not a mapping"
  else do match ← s.variable x with
    | some p =>
      match p.type with
      | .mapping .address (.mapping .address (.uint 256)) =>
        if s.invariant then
          .error s!"an invariant cannot read an entry of '{p.name}', a mapping inside a mapping"
        else .ok p
      | .mapping _ (.mapping _ _) =>
        .error s!"'{p.name}': only mappings from address to address to uint256 are supported"
      | .mapping _ _ => .error s!"'{p.name}' takes one key, not two"
      | _ => .error s!"'{p.name}' is not a mapping"
    | none =>
      if s.immutables.any (·.name == x) then .error s!"'{x}' is not a mapping"
      else .error s!"unknown name '{x}'"

/-- The key `r` of the mapping inside a mapping `x`. -/
def Scope.nestedKey (s : Scope) (x : String) (r : Typed) : Except String Term :=
  match r with
  | .addr key =>
    if !key.isNestedKey then
      .error s!"a key of '{x}' must be msg.sender, address(this), address(0), a parameter, a state \
        variable, an immutable or a forall variable"
    else if key.isBound && (!s.ensures || s.readGhosts) then
      .error s!"a forall variable can be a key of '{x}' only in ensures"
    else .ok key
  | r => .error s!"a key of '{x}' must be an address, not {r.describe}"

/-- `p₁ → (p₂ → ... → q)`. -/
def assumingAll (ps : List Formula) (q : Formula) : Formula := ps.foldr .imp q

/-- The position of `x` in a list. -/
def indexOf? (x : String) : List String → Option Nat
  | [] => none
  | y :: ys => if y = x then some 0 else (indexOf? x ys).map (· + 1)

def resolve (s : Scope) : Expr → Except String Typed
  | .num n => .ok (.num (.lit n))
  | .bool b => .ok (.prop (if b then .tt else .ff))
  | .sender =>
    if s.invariant then .error "msg.sender is not part of the state: an invariant cannot read it"
    else .ok (.addr .sender)
  | .value =>
    if s.invariant then .error "msg.value is not part of the state: an invariant cannot read it"
    else .ok (.num .value)
  | .self =>
    if s.ownAddress then .ok (.addr .self)
    else .error "address(this) needs an interface that says that the contract's address matters"
  | .zeroAddress => .ok (.addr (.lit 0))
  | .result =>
    if !s.ensures then .error "result is only allowed in ensures and update"
    else match s.structResult, s.returns with
    | some _, _ => .error "result is a struct: name one of its members, result.x"
    | none, [r] => .ok (typed r.type (.result 0))
    | none, [] => .error "result needs a function that returns a value"
    | none, _ => .error "result needs a function that returns one value: give each a name in returns (...)"
  | .name x =>
    match lookup x s.bound with
    | some (i, t) => .ok (typed t (.bound i))
    | none =>
      match lookup x s.params with
      | some (i, t) => .ok (typed t (.param i))
      | none =>
        match lookup x s.returns with
        | some (i, t) =>
          if s.ensures then .ok (typed t (.result i))
          else .error s!"the return value '{x}' is only allowed in ensures and update"
        | none => do
          match ← s.variable x with
          | some p => stateVar s.old p
          | none =>
            match indexOf? x s.ghosts with
            | some i =>
              if s.readGhosts then .ok (.num (.ghost i))
              else .error s!"the ghost variable '{x}' can only be read in an invariant or an update"
            | none =>
              match ← s.immutable x with
              | some m => .ok (typed m.type (immutableTerm m))
              | none => .error (s.unknown x)
  | .index (.index (.name x) a) b => do
    let p ← s.nestedMapping x
    let outer ← s.nestedKey x (← resolve s a)
    let inner ← s.nestedKey x (← resolve s b)
    .ok (.num (.nested s.old p.slot outer inner))
  | .index m k => do
    let p ← match m with
      | .name x => s.mapping x
      | _ => .error "only a state variable can be indexed"
    match ← resolve s k with
    | .addr key => .ok (.num (.entry s.old p.slot key))
    | r => .error s!"the key of '{p.name}' must be an address, not {r.describe}"
  | .member .result path =>
    if !s.ensures then .error "result is only allowed in ensures and update"
    else match s.structResult with
      | none => .error "result has members only for a function that returns one value, a struct"
      | some r =>
        match lookup (r ++ "." ++ path) s.returns with
        | some (i, t) => .ok (typed t (.result i))
        | none => .error s!"the struct that the function returns has no member '{path}' of a value type"
  | .member (.index (.name x) k) path => do
    let (p, places) ← s.structMapping x
    match ← resolve s k with
    | .addr key =>
      match findPlaced? places path with
      | some m => memberVar s.old p.slot key m
      | none =>
        match (places.map (·.name)).find? (isMemberOf path) with
        | some y => .error s!"'{path}' is a struct: name one of its members, such as {p.name}[a].{y}"
        | none => .error s!"the struct in '{p.name}' has no member '{path}'"
    | r => .error s!"the key of '{p.name}' must be an address, not {r.describe}"
  | .member _ _ => .error "only a state variable, an entry m[k], a parameter and a return value have members"
  | .sum m => do
    let p ← s.mapping m
    .ok (.num (.sum s.old p.slot))
  | .old e =>
    if !s.ensures then .error "old(...) is only allowed in ensures and update"
    else if s.old then .error "old(...) inside old(...)"
    else resolve { s with old := true } e
  | .max t =>
    match t with
    | .uint bits => .ok (.num (.lit (2 ^ bits - 1)))
    | .int bits => .ok (.num (.lit (2 ^ (bits - 1) - 1)))
    | _ => .error s!"type({t.name}).max needs an integer type"
  | .min t =>
    match t with
    | .uint _ => .ok (.num (.lit 0))
    | .int bits => .ok (.num (.sub (.lit 0) (.lit (2 ^ (bits - 1)))))
    | _ => .error s!"type({t.name}).min needs an integer type"
  | .not e => do
    match ← resolve s e with
    | .prop p => .ok (.prop (.not p))
    | r => .error s!"'!' needs a proposition, not {r.describe}"
  | .bin op a b => do
    let ra ← resolve s a
    let rb ← resolve s b
    let mismatch : Except String Typed :=
      .error s!"'{op.symbol}' cannot take {ra.describe} and {rb.describe}"
    match op, ra, rb with
    | .add, .num x, .num y => .ok (.num (.add x y))
    | .sub, .num x, .num y => .ok (.num (.sub x y))
    | .mul, .num x, .num y => .ok (.num (.mul x y))
    | .div, .num x, .num y => .ok (.num (.div x y))
    | .mod, .num x, .num y => .ok (.num (.mod x y))
    | .pow, .num x, .num y => .ok (.num (.pow x y))
    | .lt, .num x, .num y => .ok (.prop (.lt x y))
    | .le, .num x, .num y => .ok (.prop (.le x y))
    | .gt, .num x, .num y => .ok (.prop (.lt y x))
    | .ge, .num x, .num y => .ok (.prop (.le y x))
    | .eq, .num x, .num y => .ok (.prop (.eq x y))
    | .eq, .addr x, .addr y => .ok (.prop (.eq x y))
    | .eq, .bytes m x, .bytes n y => if m = n then .ok (.prop (.eq x y)) else mismatch
    | .eq, .prop p, .prop q => .ok (.prop (.iff p q))
    | .ne, .num x, .num y => .ok (.prop (.not (.eq x y)))
    | .ne, .addr x, .addr y => .ok (.prop (.not (.eq x y)))
    | .ne, .bytes m x, .bytes n y => if m = n then .ok (.prop (.not (.eq x y))) else mismatch
    | .ne, .prop p, .prop q => .ok (.prop (.not (.iff p q)))
    | .and, .prop p, .prop q => .ok (.prop (.and p q))
    | .or, .prop p, .prop q => .ok (.prop (.or p q))
    | .imp, .prop p, .prop q => .ok (.prop (.imp p q))
    | _, _, _ => mismatch
  | .cond c a b => do
    let rc ← resolve s c
    let ra ← resolve s a
    let rb ← resolve s b
    let mismatch : Except String Typed := .error s!"'?:' needs two numbers, two addresses or two \
      bytesN of the same N, not {ra.describe} and {rb.describe}"
    match rc, ra, rb with
    | .prop p, .num x, .num y => .ok (.num (.ite p x y))
    | .prop p, .addr x, .addr y => .ok (.addr (.ite p x y))
    | .prop p, .bytes m x, .bytes n y => if m = n then .ok (.bytes m (.ite p x y)) else mismatch
    | .prop _, _, _ => mismatch
    | _, _, _ => .error s!"the condition of '?:' must be a proposition, not {rc.describe}"
  | .all t x body => do
    if s.declares x then .error s!"the name '{x}' is already used"
    else match ← resolve { s with bound := ⟨t, x⟩ :: s.bound } body with
      | .prop p =>
        let entries := distinctEntries ((p.nestedEntries false).filter (·.isBound))
        .ok (.prop (.all t.bound (assumingAll (slotFacts s.slots s.entries entries) p)))
      | r => .error s!"the body of forall must be a proposition, not {r.describe}"

/-- `p₁ ∧ (p₂ ∧ ...)`, or `tt` for no formula. -/
def conj : List Formula → Formula
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conj ps)

/-- `p₁ ∨ (p₂ ∨ ...)`, or `ff` for no formula. -/
def disj : List Formula → Formula
  | [] => .ff
  | [p] => p
  | p :: ps => .or p (disj ps)

/-- The first name that appears twice. -/
def duplicate? : List String → Option String
  | [] => none
  | x :: xs => if x ∈ xs then some x else duplicate? xs

/-- The second occurrence of the first name that appears twice, with its position. -/
def repeated? : List (String × Nat) → Option (String × Nat)
  | [] => none
  | (x, _) :: rest =>
    match rest.find? (·.1 = x) with
    | some q => some q
    | none => repeated? rest

/-- The last part of a full name: `Position` for `Vault.Position`. -/
def lastPart (x : String) : List Char := (x.toList.reverse.takeWhile (· != '.')).reverse

/-- The full name of the struct written `x`. -/
def structNamed (structs : List StructDecl) (x : String) : Except String String :=
  match (structs.filter fun s => s.name == x || lastPart s.name == x.toList).map (·.name) with
  | [] => .error s!"unknown type '{x}': no struct of the contract's state variables, parameters or return \
      values has this name"
  | [y] => .ok y
  | ys =>
    if ys.contains x then .ok x
    else .error s!"'{x}' is the name of several structs: write one of {", ".intercalate ys}"

/-- Parameters or return values with the full names of their structs. -/
def withStructs (structs : List StructDecl) (pos : Nat) (ps : List Param) : Except Error (List Param) :=
  ps.mapM fun p => match p.type with
    | .struct x => match structNamed structs x with
      | .ok y => .ok { p with type := .struct y }
      | .error msg => .error ⟨pos, msg⟩
    | _ => .ok p

/-- Parameters or return values with each struct replaced by its members, named by their paths. -/
def flatten (structs : List StructDecl) (ps : List Param) : List Param :=
  (expand structs (ps.map fun p => ⟨p.name, p.type⟩)).map fun m => ⟨m.type, m.name⟩

/-- The return values `rs`, with a name for a struct that is the only one: its members are found by it. -/
def nameStructResult (rs : List Param) : List Param × Option String :=
  match rs with
  | [⟨.struct s, x⟩] =>
    let x := if x == "" then "result" else x
    ([⟨.struct s, x⟩], some x)
  | rs => (rs, none)

/-- Whether a type is not one of a value. -/
def isStored : SolType → Bool
  | .mapping _ _ | .struct _ => true
  | _ => false

/-- Where a clause of `f` is, for a contract with the interface `i`, state variables `vars` and ghost
    variables `ghosts`, when the clauses of `f` name the entries `entries` of mappings inside mappings. The
    parameters and return values of `f` are those of `flatten`. -/
def clauseScope (i : Interface) (vars : List Placed) (ghosts : List String) (entries : List NestedEntry)
    (f : Function) (structResult : Option String) (k : ClauseKind) : Scope :=
  let after := match k with
    | .ensures | .update _ | .emits _ _ => true
    | _ => false
  let readGhosts := match k with
    | .update _ => true
    | _ => false
  { vars, params := f.params, bound := [], returns := f.returns, ensures := after, old := false, ghosts,
    readGhosts, invariant := false, slots := slotCount vars, entries, immutables := i.immutables,
    ownAddress := i.ownAddress, structs := i.structs, structResult }

/-- The meaning of one clause of a function whose clauses of kind `k` are in `scope k`: a proposition. -/
def clause (scope : ClauseKind → Scope) (c : Clause) : Except Error Formula :=
  match resolve (scope c.kind) c.expr with
  | .ok (.prop p) => .ok p
  | .ok r => .error ⟨c.pos, s!"a clause must be a proposition, not {r.describe}"⟩
  | .error msg => .error ⟨c.pos, msg⟩

/-- The formulas of the clauses of `f` of kind `k`, in order. -/
def clausesOf (scope : ClauseKind → Scope) (f : Function) (k : ClauseKind) : Except Error (List Formula) :=
  (f.clauses.filter (·.kind = k)).mapM (clause scope)

/-- The value each ghost variable has after a call of `f`, in the order they are declared: what
    `update` says, or its value before the call. -/
def updates (scope : ClauseKind → Scope) (ghosts : List String) (f : Function) :
    Except Error (List Term) := do
  let ups := f.clauses.filterMap fun c => match c.kind with
    | .update x => some (x, c)
    | _ => none
  if let some (x, pos) := repeated? (ups.map fun (x, c) => (x, c.pos)) then
    throw ⟨pos, s!"the ghost variable '{x}' is updated twice"⟩
  if let some (x, c) := ups.find? fun (x, _) => !ghosts.contains x then
    throw ⟨c.pos, s!"unknown ghost variable '{x}'"⟩
  (List.range ghosts.length).zip ghosts |>.mapM fun (n, x) =>
    match ups.lookup x with
    | none => .ok (.ghost n)
    | some c =>
      match resolve (scope c.kind) c.expr with
      | .ok (.num t) => .ok t
      | .ok r => .error ⟨c.pos, s!"the value of a ghost variable must be a number, not {r.describe}"⟩
      | .error msg => .error ⟨c.pos, msg⟩

/-- That the value of an event's argument of type `t`, the innermost bound variable, is the one `r` gives,
    if `r` is of the right kind. -/
def eventValue (t : SolType) (r : Typed) : Option Formula :=
  match typed t (.bound 0), r with
  | .num x, .num y | .addr x, .addr y => some (.eq x y)
  | .bytes m x, .bytes n y => if m = n then some (.eq x y) else none
  | .prop p, .prop q => some (.iff p q)
  | _, _ => none

/-- `1 parameter`, `2 parameters`. -/
def countParams (n : Nat) : String := if n = 1 then "1 parameter" else s!"{n} parameters"

/-- The event `name` with `n` parameters that a clause means. -/
def findEvent (events : List Event) (name : String) (n : Nat) : Except String Event :=
  match events.filter (·.name == name) with
  | [] => .error s!"the contract has no event '{name}'"
  | named =>
    match named.filter (·.params.length == n), named with
    | [e], _ => .ok e
    | [], [e] => .error s!"the event '{name}' has {countParams e.params.length}, not {n}"
    | [], _ => .error s!"no event '{name}' has {countParams n}"
    | _, _ => .error s!"'{name}' is the name of several events with {countParams n}, which a \
        specification cannot tell apart"

/-- The meaning of the arguments `args` of the event `name`, the first of which is number `k`. -/
def eventArgs (s : Scope) (name : String) (k : Nat) :
    List EventParam → List Expr → Except String (List EmitArg)
  | p :: ps, arg :: args => do
    let some t := p.type
      | .error s!"parameter {k} of the event '{name}' has a type that a specification cannot describe"
    -- the value has no name that an expression could use
    let r ← resolve { s with bound := ⟨t, ""⟩ :: s.bound } arg
    let some value := eventValue t r
      | .error s!"argument {k} of '{name}' must be {(typed t (.bound 0)).describe}, not {r.describe}"
    return ⟨t, p.indexed, value⟩ :: (← eventArgs s name (k + 1) ps args)
  | _, _ => .ok []

/-- The meaning of the `emits` clauses of `f`, in order, whose clauses of kind `k` are in `scope k`, for the
    events `known` that the contract can emit. -/
def emits (scope : ClauseKind → Scope) (known : List Event) (f : Function) : Except Error (List EmitSpec) :=
  f.clauses.filterMapM fun c =>
    match c.kind with
    | .emits name args => do
      let cond ← clause scope c
      let spec : Except String EmitSpec := do
        let e ← findEvent known name args.length
        let args ← eventArgs (scope c.kind) name 1 e.params args
        return ⟨if e.anonymous then none else some e.topic, args, cond⟩
      match spec with
      | .ok e => .ok (some e)
      | .error msg => .error ⟨c.pos, msg⟩
    | _ => .ok none

/-- One checked function. The structs in its parameters and return values have their full names. -/
def function (i : Interface) (vars : List Placed) (ghosts : List String) (f : Function) :
    Except Error FunSpec := do
  let names := f.params.map (·.name)
  if let some x := duplicate? names then throw ⟨f.pos, s!"the parameter '{x}' is declared twice"⟩
  if let some x := names.find? (fun x => vars.any (named x ·.name)) then
    throw ⟨f.pos, s!"the parameter '{x}' has the name of a state variable"⟩
  if let some x := names.find? (fun x => i.immutables.any (·.name = x)) then
    throw ⟨f.pos, s!"the parameter '{x}' has the name of an immutable"⟩
  if let some x := names.find? ghosts.contains then
    throw ⟨f.pos, s!"the parameter '{x}' has the name of a ghost variable"⟩
  let returned := (f.returns.map (·.name)).filter (· != "")
  if let some x := duplicate? returned then throw ⟨f.pos, s!"the return value '{x}' is declared twice"⟩
  if let some x := returned.find? names.contains then
    throw ⟨f.pos, s!"the return value '{x}' has the name of a parameter"⟩
  if let some x := returned.find? (fun x => vars.any (named x ·.name)) then
    throw ⟨f.pos, s!"the return value '{x}' has the name of a state variable"⟩
  if let some x := returned.find? (fun x => i.immutables.any (·.name = x)) then
    throw ⟨f.pos, s!"the return value '{x}' has the name of an immutable"⟩
  if let some x := returned.find? ghosts.contains then
    throw ⟨f.pos, s!"the return value '{x}' has the name of a ghost variable"⟩
  let sig := signature f.name (f.params.map (·.type)) (structTuples i.structs)
  let entry ← match f.unselected with
    | none => match i.selectors.lookup sig with
      | some n => pure (Entry.selector n)
      | none => throw ⟨f.pos, s!"the contract has no function {sig}"⟩
    | some u => do
      if !i.unselected.contains u then throw ⟨f.pos, s!"the contract has no `{u.name}` function"⟩
      pure <| match u with
        | .receive => .receive
        | .fallback => .fallback (i.selectors.map (·.2)) (i.unselected.contains .receive)
  -- from here on, a struct is its members
  let (returns, structResult) := nameStructResult f.returns
  let takesStruct := f.params.any (isStored ·.type)
  let f := { f with params := flatten i.structs f.params, returns := flatten i.structs returns }
  if let some p := (f.params ++ f.returns).find? (isStored ·.type) then
    throw ⟨f.pos, s!"'{p.name}' has the type {p.type.name}, which is not one of a parameter or a return value"⟩
  let resolved (entries : List NestedEntry) : Except Error FunSpec := do
    let scope := clauseScope i vars ghosts entries f structResult
    let requires ← clausesOf scope f .requires
    let revertsIf ← clausesOf scope f .revertsIf
    let ensures ← clausesOf scope f .ensures
    let updates ← updates scope ghosts f
    let events ← emits scope i.events f
    return { name := f.name, params := f.params, returns := f.returns.map (·.type), entry,
             requires := conj requires, revertsIf := disj revertsIf, ensures := conj ensures, updates,
             slots := conj (slotFacts (slotCount vars) [] entries), emits := events,
             written := if takesStruct then some sig else none }
  -- a `forall` assumes that its entries `m[a][b]` do not collide with those of the whole function, so
  -- the clauses are read once to find these
  let r ← resolved []
  match closedEntries r.nestedEntries with
  | [] => return r
  | entries => resolved entries

/-- The ghost variables of a file, checked: `uint256`, and names that are neither state variables
    nor immutables nor declared twice. -/
def ghostDecls (i : Interface) (vars : List Placed) (gs : List Ghost) : Except Error (List (String × Nat)) := do
  if let some (x, pos) := repeated? (gs.map fun g => (g.name, g.pos)) then
    throw ⟨pos, s!"the ghost variable '{x}' is declared twice"⟩
  gs.mapM fun g => do
    if vars.any (named g.name ·.name) then
      throw ⟨g.pos, s!"the ghost variable '{g.name}' has the name of a state variable"⟩
    if i.immutables.any (·.name = g.name) then
      throw ⟨g.pos, s!"the ghost variable '{g.name}' has the name of an immutable"⟩
    if g.type ≠ .uint 256 then
      throw ⟨g.pos, s!"only uint256 ghost variables are supported, not {g.type.name}"⟩
    if g.init ≥ 2 ^ 256 then
      throw ⟨g.pos, s!"the initial value of the ghost variable '{g.name}' is not a uint256"⟩
    return (g.name, g.init)

/-- The meaning of an invariant: a proposition about one state. -/
def invariant (i : Interface) (vars : List Placed) (ghosts : List String) (c : Clause) :
    Except Error Formula :=
  let scope : Scope :=
    { vars, params := [], bound := [], returns := [], ensures := false, old := false, ghosts,
      readGhosts := true, invariant := true, slots := slotCount vars, entries := [],
      immutables := i.immutables, ownAddress := i.ownAddress, structs := i.structs, structResult := none }
  match resolve scope c.expr with
  | .ok (.prop p) => .ok p
  | .ok r => .error ⟨c.pos, s!"an invariant must be a proposition, not {r.describe}"⟩
  | .error msg => .error ⟨c.pos, msg⟩

/-- The most slots that a value of one of the mappings in `vars` takes: more than 1 only for a struct. -/
def entrySlots (structs : List StructDecl) (vars : List Placed) : Nat :=
  (vars.map fun p => match p.type with
    | .mapping _ (.struct s) => (structLayout structs s).elim 1 slotCount
    | _ => 1).foldl max 1

end Resolve

/-- Checks `s` against the interface `i`. -/
def check (i : Interface) (s : SpecFile) : Except Error Checked := do
  if s.contract ≠ i.contract then
    throw ⟨s.pos, s!"this specification is for '{s.contract}', but the contract is '{i.contract}'"⟩
  let vars := layout i.vars i.structs
  let ghosts ← Resolve.ghostDecls i vars s.ghosts
  let names := ghosts.map (·.1)
  let invs ← s.invariants.mapM (Resolve.invariant i vars names)
  let functions ← s.functions.mapM fun f => do
    let params ← Resolve.withStructs i.structs f.pos f.params
    let returns ← Resolve.withStructs i.structs f.pos f.returns
    return { f with params, returns }
  let fs ← functions.mapM (Resolve.function i vars names)
  if let some u := s.functions.findSome? fun f => f.unselected.bind fun u =>
      (i.selectors.lookup (u.name ++ "()")).map fun _ => (u, f.pos) then
    throw ⟨u.2, s!"the contract also has a function named {u.1.name}(): a specification cannot tell \
      the two apart"⟩
  let sigs := functions.map fun f =>
    (signature f.name (f.params.map (·.type)) (structTuples i.structs), f.pos)
  if let some (sig, pos) := Resolve.repeated? sigs then
    throw ⟨pos, s!"the function {sig} is specified twice"⟩
  if let some u := i.unselected.find? fun u => !(s.functions.map (·.unselected)).contains (some u) then
    throw ⟨s.pos, s!"the `{u.name}` function has no specification: write {u.name}() \{ ... }"⟩
  if let some (sig, _) := i.selectors.find? fun (sig, _) => !(sigs.map (·.1)).contains sig then
    throw ⟨s.pos, s!"the function {sig} has no specification"⟩
  let hasMapping := vars.any fun p => match p.type with
    | .mapping _ _ => true
    | _ => false
  let entrySlots := Resolve.entrySlots i.structs vars
  return { contract := s.contract, slotsHyp := if hasMapping then some (slotCount vars) else none,
           functions := fs, ghosts, invariant := Resolve.conj invs, ownAddress := i.ownAddress,
           hasImmutables := !i.immutables.isEmpty,
           membersHyp := if entrySlots > 1 then some entrySlots else none }

/-- The specification written in `text`, checked against `i`, or an error with a line and column. -/
def checkText (i : Interface) (text : String) : Except String Checked := do
  let s ← Parser.parse text
  match check i s with
  | .ok c => .ok c
  | .error e => .error (e.render text)

end Ratsol.Spec
