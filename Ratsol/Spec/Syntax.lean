import Ratsol.Abi.Types

/-!
# Specification syntax

A specification file (`.spec`) states, for some functions of one contract, when a call reverts and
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
(the function's return value), `==>` (implication) and `forall (T x) e`. Numbers are mathematical
integers: `+`, `-` and `*` never wrap around, so `type(uint256).max` is the largest value that does
not overflow.
-/

namespace Ratsol.Spec.Syntax

open Ratsol.Abi

inductive BinOp where
  | add | sub | mul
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
  /-- `result`: the function's return value. -/
  | result
  /-- A parameter, a bound variable or a state variable. -/
  | name (x : String)
  /-- `m[k]`. -/
  | index (m k : Expr)
  /-- `old(e)`: `e` in the state before the call. -/
  | old (e : Expr)
  /-- `type(T).max`. -/
  | max (t : SolType)
  /-- `!e`. -/
  | not (e : Expr)
  | bin (op : BinOp) (a b : Expr)
  /-- `c ? a : b`. -/
  | cond (c a b : Expr)
  /-- `forall (T x) body`. -/
  | all (t : SolType) (x : String) (body : Expr)
  deriving DecidableEq, Repr, Inhabited

inductive ClauseKind where
  /-- An assumption about the call. -/
  | requires
  /-- A condition under which the call reverts. -/
  | revertsIf
  /-- A condition that holds after a call that does not revert. -/
  | ensures
  deriving DecidableEq, Repr, Inhabited

/-- One clause, and the byte offset of its keyword in the file, for error messages. -/
structure Clause where
  kind : ClauseKind
  expr : Expr
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

structure Param where
  type : SolType
  name : String
  deriving DecidableEq, Repr, Inhabited

/-- The specification of one function, and the byte offset of its `function` keyword. -/
structure Function where
  name : String
  params : List Param
  returns : Option SolType
  clauses : List Clause
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A specification file: the contract it is about, the byte offset of that name, and its functions
in the order written. -/
structure SpecFile where
  contract : String
  pos : Nat
  functions : List Function
  deriving DecidableEq, Repr, Inhabited

end Ratsol.Spec.Syntax
