# What a result relies on

A `PROVED` result is a theorem the Lean kernel accepted. This page lists what has to be right for that theorem to mean something about the contract on chain: the trusted computing base, and the assumptions of the model. A result of `ratsol-core` repeats the list in short under `trusted` (`Ratsol/Verify/Result.lean`).

## Summary

| Trusted | What goes wrong if it is wrong | How it is checked |
|---|---|---|
| The specification | The theorem says something other than what was meant | A person reviews it; the result has its SHA-256 |
| [The Yul and EVM semantics](#the-semantics) | The theorem is about a machine that is not the EVM | Ethereum's conformance tests, a differential test against the EVM, a review of the interpreter |
| [The Yul parser, and the translation of specifications](#reading-the-yul-and-the-specification) | The theorem is about other code, or another property | A round trip for the parser; mutants that must not be proved |
| The storage layout and ABI rules | The theorem names the wrong slot or selector | Compared with `solc`'s output on every run |
| [`ratsol-core`](#ratsol-core-and-ratsol-cli) and `ratsol-cli` | The report does not match what Lean checked | Unit tests and end-to-end tests |
| [The Lean kernel](#the-lean-kernel-and-its-axioms) and three axioms | A false statement is accepted | Lean's own kernel; `leanchecker` replays the proof |
| [cvc5's library does no harm](#cvc5s-library) while Lean runs | Its code changes Lean or `ratsol-core` on disk, and any result can be wrong | Its archive has a pinned SHA-256; what it could do to the proof alone is checked again without it |
| [keccak256 has no collision](#keccak256) on the slots a theorem names | A theorem about a mapping says nothing | Cannot be proved; it is a hypothesis in the theorem's statement |
| [`solc`, from Yul to bytecode](#from-yul-to-bytecode) | The deployed code does not do what its Yul does | Not checked by RatSOL |
| [The constructor returns the runtime code](#from-the-constructor-to-the-deployed-code) | The contract on chain has other code than the one the theorem is about | A check that refuses constructors that can return other code; proved for five examples |

**Not trusted:** the proof automation (`vc_meets`, `vc_deployment`, `vc_solver`), the answers of the SMT solver cvc5, lean-smt, and whoever wrote the contract. A mistake in one of them leaves a goal open or gives a proof the kernel rejects. That cvc5's library is not malicious is another matter: see [cvc5's library](#cvc5s-library).

## The semantics

The theorems run the contract on [RatSOL-labs/EVMYulLean](https://github.com/RatSOL-labs/EVMYulLean), a fork of Nethermind's formal model of Yul and the EVM. `lakefile.lean` pins it by the tag `ratsol-v0.8`, and `lake-manifest.json` by commit. `ratsol` 0.2.0 and 0.2.1 use `ratsol-v0.7`, and 0.1.0 uses `ratsol-v0.6`. The fork starts from upstream commit `047f630`, and what the fork changed in the semantics can be reviewed as one diff:

```bash
git diff upstream-047f630 ratsol-v0.8 -- EvmYul
```

For an older `ratsol`, compare with its tag instead; the semantics of `ratsol-v0.7` and `ratsol-v0.8` is the same. The changes port it to a newer Lean, fix bugs of the Yul interpreter, keep the data of a `revert`, let creation code read its own bytes, keep the values of immutables (since `ratsol-v0.7`), and define zero padding so that the kernel can compute it.

What supports it, in the fork's `docs/` and in this repository:

- `CONFORMANCE.md`: 22,330 of the 22,332 Cancun blockchain tests of Ethereum pass; the other two are about block validation. They ran on the fork at `ratsol-v0.3`. They run EVM bytecode, so they cover the operations Yul shares with the EVM, not Yul's own control flow.
- `INTERPRETER-REVIEW.md`: a review of the Yul interpreter, with the bugs it found.
- `difftest/`: Yul programs and deployments run on the semantics and on the EVM, with the same outcome (see [TESTING.md](TESTING.md#testing-the-semantics)).

These are tests and a review, not a proof that the model is the EVM.

### What the model leaves out

- **Gas.** It is not modelled, so nothing is said about running out of gas.
- **Memory too far out to pay for.** On the EVM, the cost of memory grows with the square of the highest address in use, so an access far enough out fails whatever gas the call has. In the semantics it does not. A contract is `UNSUPPORTED` if its Yul is known to use memory after the first 2^30 bytes, which costs more than 2^41 gas (on `main`, not in a release yet; see [VERIFYING.md](VERIFYING.md#memory-that-no-gas-pays-for)). "Known" means that the code itself makes the address or the length that large. These are not refused, and a result about them can be `PROVED` although the call runs out of gas on chain:
  - an address or a length that depends on a parameter, such as `log0(add(x, shl(200, 1)), 1)` or `new bytes(n)`, or on storage, memory or a hash. That includes a free memory pointer that assembly sets far out, where `solc` reads it back from memory;
  - one below 2^30 that is still too much for a block: on Ethereum, a few million bytes.

  The check is a program, not a theorem, so it is trusted (`Ratsol/Verify/Memory.lean`).
- **The environment.** The state holds one account, in a default block and transaction. A contract that reads the rest, or calls another contract, is `UNSUPPORTED`, and so is one with loops or recursion, which the proofs do not go through (see [VERIFYING.md](VERIFYING.md#what-the-model-leaves-out)).
- **Failing reads of return data.** On the EVM, `returndatacopy` fails if it reads past the end of the return data. In the semantics it does not, so a contract that uses it is `UNSUPPORTED`.

### What the theorem does not cover

- **Other calldata.** The theorem is about calls whose calldata is exactly the selector of a function and its encoded arguments, and, for a contract with `receive` or `fallback`, about the calls that run them. For any other calldata, what happens is up to the code `solc` writes to select a function and decode its arguments. That code reverts on an unknown selector, on arguments that are too short and on a value outside its type, and ignores bytes after the arguments. For Owner, Vault, Tally, Token and Range, theorems prove the reverts on an unknown selector and on short calldata; for other contracts this is trusted. A contract whose source reads calldata itself, with `msg.data` or in inline assembly, is `UNSUPPORTED`, and so is one that inherits from a contract that does, or is compiled with a library or a free function that does, even if it does not call that code. The same holds for a contract whose inline assembly sets a calldata variable, such as `a.offset := 4`, and for one that has both inline assembly and a pointer to a function with a calldata parameter or return value: Solidity code could then read calldata anywhere, or take an argument for a value of another type. If there is inline assembly, the Yul is checked too: the code of each function must read no calldata after its arguments, and must not depend on how much follows them (`Ratsol/Verify/Calldata.lean`). That check is a program, not a theorem, so it is trusted.
- **`receive` and `fallback`.** `receive` is proved for empty calldata, and `fallback` for every calldata that selects no function and does not go to `receive`. A specification cannot mention the calldata, so a `fallback` that takes it as a parameter stays `UNSUPPORTED`.
- **Bytes after the constructor's arguments.** The theorem about the deployment is about the creation code followed by exactly the encoded arguments. Whoever deploys the contract may send more bytes, and the deployed code is the same. The code `solc` writes ignores them, and reverts on arguments that are too short or outside their type; this is trusted. Inline assembly in a constructor could read them and leave a storage that breaks the invariant. So a contract whose specification has an invariant is `UNSUPPORTED` if its constructor can run `codesize` or `codecopy` in inline assembly, or if it has parameters and can run any inline assembly, since `solc` copies the added bytes to memory (see [VERIFYING.md](VERIFYING.md#bytes-after-the-constructors-arguments)). That check is a program that reads `solc`'s AST, not a theorem, so it is trusted (`Ratsol/Solc/Creation.lean`, `checkInitcode` in `Ratsol/Verify/Input.lean`).
- **The types in `returns (...)`.** They are not compared with the contract's. A wrong one changes what the specification says about the returned values. Only a struct is compared by name, for parameters and return values: the ABI tuple does not say which member is which.
- **Events.** `emits` lists the events of a call; a function without `emits` clauses says nothing about its events, and neither does any specification about those of the constructor.

## Reading the Yul and the specification

The theorem is about two texts, `solc`'s `irOptimized` output and the specification, read into the Lean file byte for byte. The kernel checks that the parser reads the Yul as the code the proof runs. These definitions give the texts their meaning, and are trusted as definitions:

- the parser and its lowering to the semantics' syntax tree (`Ratsol/Yul/`). The tree is printed again and must give back the text (see [READING-SOLC.md](READING-SOLC.md#reading-solcs-yul));
- the translation of a specification into statements (`Ratsol/Spec/`). Each mutant in `ratsol-examples` with a specification must fail it.

The theorem also takes the contract's interface: its state variables, immutables, selectors and, if the specification has `emits` clauses, events, and whether its address matters. `ratsol-core` reads the declarations from `solc`'s AST, computes slots, selectors and the topics of events by Lean's own rules (`Ratsol/Layout/`, `Ratsol/Abi/`), and stops with `ERROR` if they differ from the ones `solc` reports. For the theorem about the deployment it also takes the bytecode and the types of the constructor's parameters from `solc`'s output; nothing compares those types with the Yul. An immutable has no place that `solc` reports, so its name, type and number are taken from the AST as they are.

## ratsol-core and ratsol-cli

`ratsol-core` is compiled Lean code, so the Lean compiler is trusted to run it as written. It writes the file Lean checks, with its statement, and turns Lean's messages into the result. `ratsol-cli` is trusted for one thing: that the Yul and the bytecode in a result come from one run of an official `solc` binary.

## The Lean kernel and its axioms

A result is `PROVED` only if Lean exits with code 0 and no error, and the theorem depends on nothing but Lean's standard axioms, `propext`, `Classical.choice` and `Quot.sound`. An unfinished proof (`sorryAx`) and native evaluation (`native_decide`, `bv_decide`) are refused, so the Lean compiler is not trusted for the proof itself.

### cvc5's library

cvc5's native code runs inside the Lean process that checks the proof, with the rights of whoever runs `ratsol`. An answer of cvc5 that is wrong does no harm, because the kernel checks its proof. Code made to deceive could do anything in that process, such as declare another theorem under the expected name, or report axioms that are not the real ones. Two things stand against that.

**The archives are pinned.** cvc5's library comes from a release archive on GitHub, whose owner can replace it. `lakefile.lean` requires [RatSOL-labs/lean-cvc5](https://github.com/RatSOL-labs/lean-cvc5), a fork of lean-cvc5 whose build has the SHA-256 of each archive it downloads and stops if a file is another one. This says that the library is the one of when the hash was written down, not that anyone read its code. The archives of `ratsol` 0.2.2 and before are not checked.

**The proof is checked again without the library** (`Ratsol/Verify/Recheck.lean`, `recheck` in `Ratsol/Verify/Run.lean`). `lean` writes the proof to a file, `Verify.olean`, and before a result is `PROVED`, processes that do not load the library check a copy of it:

1. Lean elaborates the statements again, without proofs, from the texts `ratsol-core` has in memory.
2. `ratsol-core` compares the two files. The proof's file must import the same modules and declare the expected theorems, with the same statements and the same definitions behind them, `contractDeploys` included. All the axioms they depend on must be the three above, and nothing they depend on may be `unsafe`.
3. `leanchecker` replays the declarations of the proof's file through the kernel.

`lake exe recheckForgeries` makes forged files, such as another theorem under the expected name, a hidden axiom or a changed specification, and checks that each is refused.

An `.olean` stores, inside each expression and each universe level, data the kernel trusts: the range of an expression's loose bound variables, which `instantiate` uses to skip a subterm it need not descend, and flags for free variables, metavariables and universe parameters. A file whose stored range is too small could keep a bound variable from being substituted, and a cleared parameter flag could keep a universe parameter from being substituted; `leanchecker` reads those stored values. The second check recomputes the range and the flags of every expression and level from its shape and refuses the file if any stored value differs; no expression that Lean itself built can differ, so an honest file passes. The cached hash is not recomputed, because a wrong hash can only make an equality test answer that two equal expressions differ, which makes a check fail rather than wrongly succeed.

This second check does not protect against code that changes the files of Lean, Ratsol or `ratsol-core` on disk, that leaves another process running, or that writes a file which breaks the program that reads it in a way the recomputation above does not cover. Against those there is only the hash. Other packages that the build downloads ready-made (Mathlib's cache, ProofWidgets, and lean-auto with the prover zipperposition) have no pinned hash.

## keccak256

`solc` stores `m[k]` at a keccak256 hash, and the semantics computes that hash with `ffi.KEC`, which calls a C implementation. There are two separate things to trust.

**That there is no collision.** To the kernel, the function behind `ffi.KEC` is `opaque`: a proof knows nothing about its values. A theorem about a contract with a mapping therefore has a hypothesis, `MappingSlotsInjective n` (`Ratsol/Layout/Mapping.lean`): for address keys and mappings at slots below `n`, different entries have different slots, and none of these is below `n`. It is not an axiom, so it shows in the statement of every theorem that uses it. Nobody can prove it of keccak256; finding a counterexample means finding a collision, or a hash that is a very small number. It is stated for address keys only, because for 256-bit keys no function has the property, and a theorem that assumed it would be empty. A contract with a mapping to structs of several slots adds `MemberSlotsInjective n w` (`Ratsol/Layout/MemberSlot.lean`): the `w` slots from the one of an entry on overlap with those of no other entry, and none is below `n` (supported on `main`, not in a release yet). Of an entry `m[a][b]` of a mapping inside a mapping it says nothing. A theorem whose specification names such entries has hypotheses about those entries only (`NestedSlotApart` and `NestedSlotsDistinct`, `Ratsol/Layout/NestedMapping.lean`), inside the `forall` for keys that a `forall` binds, because no function has the property for every pair of addresses.

**That the C code computes keccak256.** No proof runs it. Compiled code does, in three places:

| Use | If the C code were wrong |
|---|---|
| Selectors | They would differ from `solc`'s, and the result would be `ERROR` |
| The bytecode hashes in the result | They would not match the hash of the code on chain |
| The replay of a counterexample on a contract with a mapping | The call might break the specification only with the wrong slots |

The differential test compares its `keccak256` with the EVM's. The SHA-256 of the specification and of the Yul is computed by `Ratsol/Spec/Sha256.lean`, not by C code.

Since `ratsol-v0.8` the C code is in the fork, in `third_party/`, with the commits it was copied from; `lake exe hashTests` there checks it against known answers. With `ratsol` 0.1.0, 0.2.0 and 0.2.1, the build clones it from two other repositories at their latest commit.

## From Yul to bytecode

The theorem is about `solc`'s Yul. That the bytecode does what the Yul does, optimizer included, is trusted. The result has the keccak256 of both bytecodes: code compiled by another `solc`, or with other settings, has another hash, and the result is not about it. An older release of `solc` has more [known bugs](https://docs.soliditylang.org/en/latest/bugs.html), some of them in this step.

## From the constructor to the deployed code

A result is about the runtime code `solc` writes. The code at the contract's address is what the constructor returns. That this is the runtime bytecode, with the values of the immutables in it, is trusted, with or without an invariant. It is proved only for Owner, Vault, Tally, Token and Range. The theorem about the deployment does not say it: it is about the storage the constructor leaves and the values of the immutables.

The code `solc` writes returns the runtime bytecode, but `return` in inline assembly deploys any bytes instead, and `stop` deploys none. So a contract is `UNSUPPORTED` if its constructor can run one of them (see [VERIFYING.md](VERIFYING.md#code-that-the-constructor-returns)). If the source has inline assembly, the Yul of the creation code must also end by copying and returning the runtime object, with no other `return` and no `stop`. `selfdestruct`, `delegatecall` and `create` in a constructor are `UNSUPPORTED` as well. Assembly can still change the memory where `solc` keeps the immutables before it writes them into the code. That gives them other values, and the theorems about the functions hold for all values.

These checks are a program, not a theorem (`checkReturn` in `Ratsol/Verify/Input.lean`, `Ratsol/Solc/Creation.lean`), so they are trusted.

## What a DISPROVED result relies on

A counterexample is replayed before it is reported: `ratsol-core` runs the call on the semantics and evaluates the specification on it. `Ratsol.Replay.replay_violated` proves that a call found in violation refutes the function's statement, under the same keccak256 hypothesis, and for entries `m[a][b]` with keys that are values of the call, that their slots do not collide with other slots (`NestedSlotsApart`), and for a mapping to structs of several slots, `MemberSlotsInjective`. So such a result relies on the semantics, the parser, the translation, `solc` and the constructor as above, and also on compiled code, `ffi.KEC` included, to compute the replay as Lean defines it. The solver that proposed the call is not trusted.

## Repeating a result

The compiler, the semantics, Lean and the solver are pinned, and the result records the compiler's version and settings and the hash of each input. The solver has a time limit in seconds, so on a slower machine a result that needs it can become `UNKNOWN`. It cannot turn from `PROVED` to `DISPROVED`, or back, unless something on this page is wrong.
