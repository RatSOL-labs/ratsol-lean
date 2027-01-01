# Specifications

The specification language, what a specification means as a Lean statement, and what these statements assume of keccak256. The examples' specifications, and how each is checked, are in [EXAMPLES.md](EXAMPLES.md).

A specification says what each public function of a contract must do, in a language close to
Solidity. Specifications live in `ratsol-examples/spec/`, one `.spec` file per contract:

```
spec Owner {
  function setOwner(address newOwner) {
    reverts_if msg.value != 0 || msg.sender != owner;
    ensures owner == newOwner;
  }

  function owner() returns (address) {
    reverts_if msg.value != 0;
    ensures result == owner;
    ensures owner == old(owner);
  }
}
```

## The language

This is version 0 of the language. A function has three kinds of clauses: `requires`, assumed of the storage
before the call; `reverts_if`, which says exactly when the call reverts (several are joined with
`||`); and `ensures`, which holds after a call that does not revert (several are joined with `&&`).
Expressions are made of `msg.sender`, `msg.value`, `address(this)`, `address(0)`, the parameters, the state variables (a packed
variable is read as its own field), the immutables, `m[k]` for a mapping from `address` to `uint256`, `m[a][b]` for a
mapping from `address` to such a mapping, `old(e)` (the
value of `e` before the call, in `ensures` and `emits`), `result` (the single return value; several have names, see [below](#several-return-values)), `forall (T x) e`
(over the values of `uintN`, `intN`, `bytesN`, `address` or `bool`; its body extends as far right as
possible), `type(T).max` and `type(T).min` for `uintN` and `intN`, `-e`, `true`, `false`,
`+ - * / % **`, `< <= > >= == !=`, `&& || ! ==>` and `c ? a : b`. Arithmetic is on mathematical
integers, so `a + b` does not wrap: `balances[msg.sender] + msg.value > type(uint256).max` says that
the sum overflows. An `intN` value is the integer it stands for in two's complement, so signed and
unsigned numbers can be added and compared, and `tick + by < type(int24).min` says that the sum is too
small. `/` and `%` are Solidity's, also for a negative number, such as an `intN` or `a - b`
can be: the quotient is rounded toward zero (`-7 / 2` is `-3`) and the remainder has the sign of the
dividend (`-7 % 2` is `-1`). But an expression never reverts: `a / 0` is 0 and `a % 0` is `a`, so a
function that reverts on a zero divisor needs a `reverts_if` for it. `a ** b` is a power, which binds
tighter than `*` and associates to the right, as in Solidity; a negative exponent, which Solidity does
not allow, gives 1. A `bool` is true when it is not 0. A `bytesN` is the number its bytes write,
whatever its place in a word; it can only be compared, with `==` and `!=`, to another `bytesN` of the
same size, and has no literals. `address(0)`, which is not in a release yet, is the only address with a
literal: it can be compared with another address, be an argument of `emits` and be a key of a mapping, but it is not
the number 0, so `to == 0` is an error. A `constant` of the contract has no name in a specification: write its
value. A key of `m[a][b]` is `msg.sender`, `address(this)`, `address(0)`, a parameter, a state variable, an immutable or,
in `ensures` and `emits`, a variable of a `forall`; an invariant cannot read `m[a][b]`, and `sum` is only of a
mapping from `address` to `uint256`. A fourth kind of clause, `emits`, lists [events](#events). Not in v0: revert data, other mappings
and calls. So a custom error is like any other revert: `reverts_if` says when the call reverts, not
with which error. A specification names its contract (`spec Owner`) and specifies every function the
contract's dispatcher selects, public getters and inherited functions included, and `receive` and
`fallback` if the contract has them, exactly once; anything else is an error, so an
empty specification is not met by every contract.

### Several return values

A function that returns several values names each of them, and `ensures`
reads them by these names:

```
function quote(uint256 amountIn) returns (uint256 amountOut, bool capped) {
  reverts_if msg.value != 0;
  ensures capped == (amountIn > limit);
  ensures amountOut == (capped ? limit : amountIn) * rate;
}
```

The names are the specification's own: they need not be the contract's, which may have none, but they cannot be
those of parameters, state variables, immutables or ghost variables. A single return value is `result`, and may have a name too.

### Structs

A specification reads a struct by its members: `limits.maxDebt` for a
state variable, `positions[msg.sender].debt` for an entry of a mapping from `address`, `next.maxDebt` for
a parameter, and `position.range.low` for a member of a struct inside a struct:

```
function deposit(uint128 amount) {
  reverts_if msg.value != 0;
  reverts_if positions[msg.sender].amount + amount > type(uint128).max;
  ensures positions[msg.sender].amount == old(positions[msg.sender].amount) + amount;
  ensures positions[msg.sender].debt == old(positions[msg.sender].debt);
  ensures forall (address a) a != msg.sender ==> positions[a].amount == old(positions[a].amount);
}

function setLimits(Limits next) {
  reverts_if msg.value != 0 || msg.sender != limits.keeper;
  ensures limits.maxDebt == next.maxDebt;
}

function positionOf(address who) returns (Position) {
  reverts_if msg.value != 0;
  ensures result.debt == positions[who].debt;
}
```

The type of a parameter or return value is the name of the struct, without `memory` or `calldata`. If several
structs share the name, write it with the contract that defines it (`Lending.Position`). A struct as a
whole is no value: it cannot be compared, and `ensures` says of each member what becomes of it. The getter of
a public struct, or of a mapping to structs, returns the members one by one, as [several return
values](#several-return-values).

A contract with an array or a `string` inside a struct is `UNSUPPORTED`. A mapping inside a struct is read
as `book.shares[a]` if `book` is a state variable. A contract may also have a mapping inside a struct that is in a
mapping, or structs in a mapping inside a mapping, but a specification cannot read their entries: what it says of the other
storage after a function that writes one may stay `UNKNOWN`. `sum` cannot add up a member of the entries of a mapping.

### Events

`emits` lists the events of a call that does not revert, in the order of the calls to `emit`:

```
function pay(address to, uint128 amount) {
  reverts_if msg.value != 0;
  reverts_if amount < fee;
  emits FeePaid(msg.sender, fee) if fee != 0;
  emits Paid(msg.sender, to, amount - fee);
}
```

The list is exact: a call that emits one of these events too few or too often, with another argument or in
another order, or that emits any other event, does not meet the specification. After `if` comes the
condition under which the event is emitted. A function without an `emits` clause says nothing about its
events. To say that it emits none, write a clause whose condition is `false`, such as `emits Paid(to, to, 0) if false`.

The arguments and the condition are read like `ensures`: a state variable has its value after the call,
`old(e)` is the value of `e` before it, and `result` or the name of a return value is what the call returns.
So a function that emits the owner it replaces needs `emits OwnerChanged(old(owner), newOwner)`. An argument
is a value of the parameter's type, so nothing wraps around: with a `uint256` parameter,
`emits Paid(to, to, a - b)` is met by no call in which `a < b`.

An event is called by its name, whether the contract defines it, inherits it, or emits one of a library, of
another contract or of the file level. All its parameters must have a type a specification has: an event with a
`string`, `bytes`, array or struct among them can be emitted, but not listed, so leave `emits` out of a
function that emits one. If the contract has two events of the same name and number of parameters, the clause is an error.

As a statement, `emits` compares the log the call leaves with the clauses (`Ratsol/Spec/Emit.lean`): for each
one whose condition holds, an entry at the contract's address, with the event's topic unless it is `anonymous`,
the words of its `indexed` arguments as topics, and those of the others as data.

### `receive` and `fallback`

Each has a block of its own, without `function`:

```
receive() {
  reverts_if received + msg.value > type(uint256).max;
  ensures received == old(received) + msg.value;
}

fallback() {
  reverts_if msg.value != 0;
  ensures fallbackCalls == old(fallbackCalls) + 1;
}
```

The block of `receive` is about every call with empty calldata. The block of `fallback` is about every
call whose calldata selects no function and does not go to `receive`: calldata shorter than 4 bytes,
or whose first 4 bytes are no function's selector. Without a `receive`, that includes empty calldata. A clause cannot
mention the calldata, and a `fallback` that takes it as a parameter (`fallback(bytes calldata)`) is
not supported. Neither is a contract that has `receive` or `fallback` next to an ordinary function of the same name.

### Inherited variables and functions

A specification is about one contract, with what it inherits: it names the
state variables and immutables of the base contracts as its own, and specifies each public function the contract has in the end,
the version that overrides the others. If two state variables or immutables of the contract and its bases have the same name, which Solidity
allows if one is `private`, a specification cannot use the name.

The contract itself cannot name a `private` variable of a base contract, so there the name can mean something
else. A specification that reads such a variable is an error, which names both declarations, if the name is also:

- a constant of the contract, of a base contract, or of the file that one of them is in, imported ones included, also under another name;
- for a member `x.y` of a struct, a library, contract, enum or imported file `x`, or another variable `x`.

For example, with `uint256 private cap` in a base contract and `uint256 constant cap = 1000` in the contract, `n > cap`
would be about the variable. Rename one of them, or write `n > 1000`. A function with the
name, such as a getter `cap()`, is no error: `cap` is then the variable. Neither is a variable that
the contract can name itself, whatever a base contract or its file calls so.

### Names of parameters and return values

A specification may give parameters and return values other names than the contract does, but not the name that
another one of the function has there: for `move(address from, address to)`, `function move(address to, address from)`
is an error, since its clauses would be about the wrong one. So is `function deposit(uint256 shares)` for
`deposit(uint256 assets) returns (uint256 shares)`.

## Invariants and ghost variables

`invariant e;`, next to the functions, states a property of the
storage that every call must keep. `sum(m)` is the sum of a mapping's values over every address,
on integers. `ghost uint256 x = n;` declares a ghost variable: a value that is not in the storage,
`n` at deployment, that a function changes with `update x = e;` (read like `ensures`, with `x` its
value before the call) and keeps when it has no `update`. A ghost variable is read only in
invariants and updates, and an invariant reads only the state: the storage, the sums, the immutables,
`address(this)`, `address(0)` and the ghost variables, not `msg.sender`, `msg.value`, parameters, `result` or `old`. For example:

```
spec Vault {
  ghost uint256 deposited = 0;
  ghost uint256 withdrawn = 0;
  invariant sum(balances) + withdrawn == deposited;
  function deposit() {
    ...
    update deposited = deposited + msg.value;
  }
  ...
}
```

## Immutables

An `immutable` is named like a state variable, whatever its visibility. A function's theorem holds for
all values of the immutables, as it does for any storage, so what a function relies on is said in an
invariant, which the deployment establishes with the values the constructor sets:

```
spec Sale {
  invariant __self == address(this);
  invariant price != 0;
  invariant sold <= cap;
  ...
}
```

Without the first one, a function that starts with `require(address(this) == __self)` could revert for a
reason its `reverts_if` does not give. A `private immutable __self = address(this)` like this one is how
a contract finds out that a proxy runs its code with `delegatecall`. The theorem is about calls of the
contract itself, not about a proxy that runs its code.

An immutable never changes, so `old` makes no difference to it.

## What a specification means

`Ratsol.Spec.translate` gives one Lean statement per function: for
any storage, values of the immutables, caller, `msg.value` and arguments of the declared types (well-encoded calldata), if
`requires` holds, then the call reverts if `reverts_if` holds, and otherwise it ends normally (with a
return value that fits the declared type, if there is one) and `ensures` holds of the storage before
and after the call. If the contract's code or its specification reads `address(this)`, the statement is
also for any address of the contract (`Interface.ownAddress`); otherwise the address makes no difference,
and it is `contractAddr`. For a contract with a mapping, each statement assumes `MappingSlotsInjective n`,
with `n` the number of slots its variables use, and `MemberSlotsInjective n w` if it has a mapping to structs that take up to `w` slots, more than one; a function's statement assumes the same of the
slots of the entries `m[a][b]` its clauses name (see [Assumption: keccak256](#assumption-keccak256)). With an invariant,
each statement also quantifies over the ghost variables' values before the call, assumes the
invariant before the call, and asks for it after a call that does not revert, with the ghost
variables updated. That a deployment establishes the invariant is a separate statement about the
creation code (`Checked.initStatement`); together they say that the invariant holds after the
deployment and after every specified call. `Establishes i params deploy text` says that a deployment
`deploy`, with constructor parameters of the types `params`, establishes the invariant of `text`;
`establishes_goal` turns it into that statement, unfolded, so that it can be proved from what is
known about the contract's creation code. `params` is part of the statement, not read from the
contract: a list that does not match the constructor gives a statement about other arguments.
`DeploymentEstablishes` is the statement for the deployment `solc`'s output gives (see [Creation code and deployment](DEPLOYMENT.md)). `vc_meets` proves the functions' statements with an invariant as
it proves the others; for a sum over a mapping after the call, it relates the sum to the one before
the call, write by write (`vc_sum_facts`), so that an invariant such as `sum(balances) == total` is
kept by arithmetic. `Meets i code text`
says that `text` is a valid specification for the interface `i` and that every statement holds for
`code`. The parser, the name resolution and the translation are written with structural recursion,
so the kernel can run them.

## The hash

A report names a specification by `specHash`: the SHA-256 of the file's bytes, computed
in Lean. `lake exe specCheck` checks each example's specification against its interface and prints
the hash; `scripts/check_specs.py` checks that the snapshots here are the files in
`ratsol-examples`, byte for byte, and that Lean's hash is the one Python's `hashlib` computes. As for
the Yul snapshots, `lakefile.lean` declares the `.spec` snapshots as an input of the test library.

## Limits

The limits of the examples' proofs apply here too: fixed fuel, well-formed calldata, and Yul from a
snapshot of one pinned `solc` version. `frozen == old(frozen)` compares two bools, so it says the stored
byte is still zero or still non-zero. A statement covers calls with the selector of a specified
function, or the calls that run `receive` or `fallback` if the contract has them. In a contract without a
`fallback`, calls with an unknown selector or short calldata are left to separate theorems (in Owner's
`Dispatcher.lean` and the `Calldata.lean` of Vault, Tally, Token and Range). `ratsol-core` refuses a
contract that reads, or could read, calldata besides its parameters. The types in `returns (...)` are not
compared with the contract's: a wrong one changes what the statements say about the return data, so they
become unprovable or weaker than intended. Only the name of a struct is: `ratsol-core` refuses a
specification that names another struct than the contract for a parameter or a return value.

## Assumption: keccak256

The semantics computes keccak256 with a C function that is opaque to the Lean kernel, so a proof knows nothing about its values. Proofs that need different keys to have different slots state what they assume as an explicit hypothesis, `MappingSlotsInjective n` (`Ratsol/Layout/Mapping.lean`): for address keys and mappings at slots below `n`, different (slot, key) pairs give different slots, and none of them is below `n`. No axiom is added, so the axiom policy is unchanged, and every theorem that relies on the assumption says so in its statement.

The hypothesis is restricted on purpose. Stated for all inputs, or for 256-bit keys, it would be false for every function, and a theorem assuming it would hold for no reason. `slotsInjective_satisfiable` proves that some function does have the property as stated. Mappings with `uint256` keys will need a weaker form.

A struct in a mapping starts at the slot of its entry and goes on in the slots after it, so for a mapping to structs of several slots it is not enough that the first slots differ. `MemberSlotsInjective n w` (`Ratsol/Layout/MemberSlot.lean`), with `w` the most slots an entry takes, says that the first `w` slots of two different entries have none in common, and that none of them is below `n`. A theorem assumes it only if the contract has such a mapping. `memberSlots_satisfiable` proves that some function has the property.

`MappingSlotsInjective` says nothing of an entry `m[a][b]` of a mapping inside a mapping, whose slot is a hash of another entry's slot. Nor could a hypothesis about all of them: there are `2^320` pairs of addresses and only `2^256` slots. So a theorem assumes it only of the entries its specification names (`Ratsol/Layout/NestedMapping.lean`): `NestedSlotApart n p a b`, the entry's slot is neither below `n` nor the slot of an entry of a mapping at a slot below `n`, and `NestedSlotsDistinct`, for each two named entries, their slots are different unless the mappings and the keys are the same. For an entry whose keys a `forall` binds, the assumption is made inside the `forall`, for each value separately: `forall (address a) forall (address b) allowance[a][b] == …` speaks of every pair whose slot does not collide with the ones the function's specification names. So the specification of a function that writes `m[a][b]` should name that entry: of the slot of an entry it does not name nothing is assumed, and what it says of the rest of the storage may then stay `UNKNOWN`. `nestedSlots_satisfiable` proves that some function has all these properties for any list of entries.

## Starting a specification

`ratsol spec new` in `ratsol-cli` runs, on `solc`'s output for the contract:

```bash
lake exe ratsol-core spec-new --solc-output out.json --contract Owner --output result.json
```

The `text` in `result.json` is a skeleton specification: the contract's name and a block for each function its dispatcher selects by selector, the `external` and `public` functions first and then the getters. If there is none, `text` is `null`, and `status` and `reason` say why, as in the result of a verification.

```
// Generated by `ratsol spec new Owner` from src/Owner.sol.
// Replace each TODO with the clauses the function must meet.
spec Owner {
  function setOwner(address newOwner) {
    // TODO: reverts_if ...;
    // TODO: ensures ...;
  }

  function owner() returns (address) {
    // TODO: reverts_if ...;
    // TODO: ensures ...;
  }
}
```

No clause is inferred from the code, since the specification would then repeat the code's bugs. The comments are not clauses, so the skeleton checks as it is, but it says that no function ever reverts: a function that is not payable does not meet it.

- A parameter that a specification cannot name as Solidity does (it has no name, or the name is a keyword of the specification language, has a `$` or is a state variable's or an immutable's) is called `arg0`, `arg1`, ... by its position.
- Several return values get the names they have in Solidity, or `ret0`, `ret1`, ... by position for one that a specification cannot name.
- A function that returns a value that is not a `uintN`, an `intN`, a `bytesN`, an `address` or a `bool` gets a comment with the types in place of `returns (...)`.
- `receive` and `fallback` get their blocks after the functions.
