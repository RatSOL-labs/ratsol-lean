import Ratsol.Abi.Types

/-!
# Specification syntax

A specification file (`.spec`) states, for each function of one contract, when a call reverts and
what holds after a call that does not:

```
spec Vault {
  function withdraw(uint256 amount) {
    reverts_if msg.value != 0 || balances[msg.sender] < amount;
    ensures balances[msg.sender] == old(balances[msg.sender]) - amount;
    ensures forall (address a) a != msg.sender ==> balances[a] == old(balances[a]);
  }
}
```

This module is the tree the parser (`Ratsol.Spec.Parser`) produces: names are still names, and
nothing is checked yet. `Ratsol.Spec.Resolve` checks a tree against the contract's state variables
and gives the meaning of each name.

Expressions are written as in Solidity, plus `old(e)` (the value of `e` before the call), `result`
(the function's return value; one of several is called by the name in `returns (T x, U y)`), `==>`
(implication), `forall (T x) e` and `sum(m)` (the sum of a mapping's values over every address). Numbers are mathematical integers: `+`, `-` and `*` never wrap
around, so `type(uint256).max` is the largest value that does not overflow. `a / b` and `a % b` are
Solidity's quotient, rounded toward zero, and remainder, with the sign of `a`; no expression reverts,
so `a / 0` is 0 and `a % 0` is `a`. `-e` is `0 - e`.

A member of a struct is written as in Solidity: `limits.maxDebt` for a state variable, a parameter or
a named return value, `positions[a].debt` for an entry of a mapping and `result.debt` for the return
value. A struct as a whole is not a value: it is described member by member.

A function's `emits` clauses list the events that a call of it emits, in order, each with its arguments
and, after `if`, the condition under which it is emitted:

```
function transfer(address to, uint256 value) returns (bool) {
  emits FeePaid(msg.sender, fee) if fee != 0;
  emits Transfer(msg.sender, to, value - fee);
  ...
}
```

A specification can also state invariants, properties of the contract's state that every call keeps,
and declare ghost variables, numbers that only the specification keeps, each with a value at
deployment and updated after the calls of the functions that say so:

```
spec Vault {
  ghost uint256 deposited = 0;
  invariant sum(balances) <= deposited;
  function deposit() {
    ensures balances[msg.sender] == old(balances[msg.sender]) + msg.value;
    update deposited = deposited + msg.value;
  }
  ...
}
```
-/

namespace Ratsol.Spec.Syntax

open Ratsol.Abi

inductive BinOp where
  | add | sub | mul | div | mod | pow
  | eq | ne | lt | le | gt | ge
  | and | or | imp
  deriving DecidableEq, Repr, Inhabited

inductive Expr where
  /-- A decimal or hexadecimal number. -/
  | num (n : Nat)
  /-- `true` or `false`. -/
  | bool (b : Bool)
  /-- `msg.sender`. -/
  | sender
  /-- `msg.value`. -/
  | value
  /-- `address(this)`. -/
  | self
  /-- `address(0)`. -/
  | zeroAddress
  /-- `result`: the function's return value. -/
  | result
  /-- A parameter, a bound variable, a state variable or an immutable, or the member of one by its path,
      `x.a.b` (no name has a `.`). -/
  | name (x : String)
  /-- `m[k]`. -/
  | index (m k : Expr)
  /-- `e.path`, for a path such as `a` or `a.b`, where `e` is not a name. -/
  | member (e : Expr) (path : String)
  /-- `old(e)`: `e` in the state before the call. -/
  | old (e : Expr)
  /-- `type(T).max`. -/
  | max (t : SolType)
  /-- `type(T).min`. -/
  | min (t : SolType)
  /-- `!e`. -/
  | not (e : Expr)
  | bin (op : BinOp) (a b : Expr)
  /-- `c ? a : b`. -/
  | cond (c a b : Expr)
  /-- `forall (T x) body`. -/
  | all (t : SolType) (x : String) (body : Expr)
  /-- `sum(m)`: the sum of `m[a]` over every address `a`. `m` may be a path, as for `name`. -/
  | sum (m : String)
  deriving DecidableEq, Repr, Inhabited

inductive ClauseKind where
  /-- An assumption about the call. -/
  | requires
  /-- A condition under which the call reverts. -/
  | revertsIf
  /-- A condition that holds after a call that does not revert. -/
  | ensures
  /-- `update x = e`: the value of the ghost variable `x` after a call that does not revert. -/
  | update (x : String)
  /-- `emits event(args) if c`: an event of a call that does not revert, where the clause's expression
      is `c`, or `true` if there is no `if`. -/
  | emits (event : String) (args : List Expr)
  /-- A property of the state that every call keeps (at the level of the contract). -/
  | invariant
  deriving DecidableEq, Repr, Inhabited

/-- One clause, and the byte offset of its keyword in the file, for error messages. -/
structure Clause where
  kind : ClauseKind
  expr : Expr
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

structure Param where
  /-- For a struct, `SolType.struct` of the name as written: `Position` or `Vault.Position`. -/
  type : SolType
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- The two functions that no selector selects: `receive` runs on empty calldata, and `fallback` on
calldata that nothing else handles. -/
inductive Unselected where
  | receive
  | fallback
  deriving DecidableEq, Repr, Inhabited

/-- `receive` or `fallback`, as Solidity writes it. -/
def Unselected.name : Unselected → String
  | .receive => "receive"
  | .fallback => "fallback"

/-- The specification of one function, and the byte offset of its first word. -/
structure Function where
  /-- Which one it is, for a `receive() { ... }` or `fallback() { ... }` block. -/
  unselected : Option Unselected
  /-- The name, `receive` or `fallback` for one of those blocks. -/
  name : String
  params : List Param
  /-- The return values, with the names the specification gives them (`""` for none). -/
  returns : List Param
  clauses : List Clause
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `ghost T x = init;`: a ghost variable, its value at deployment, and the byte offset of the
`ghost` keyword. -/
structure Ghost where
  type : SolType
  name : String
  init : Nat
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A specification file: the contract it is about, the byte offset of that name, its functions, its
ghost variables and its invariants, each in the order written. -/
structure SpecFile where
  contract : String
  pos : Nat
  functions : List Function
  ghosts : List Ghost
  invariants : List Clause
  deriving DecidableEq, Repr, Inhabited

end Ratsol.Spec.Syntax
