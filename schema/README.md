# Schemas

The data contract between ratsol-lean and [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli).

`ratsol-cli` compiles the contract with `solc` and hands the raw inputs to `lake exe ratsol-core`, run from this repository:

- `solc`'s standard JSON output, unchanged;
- the specification file, unchanged;
- the name of the contract.

Everything that decides what is proved happens in Lean: reading the output, checking the specification, stating the theorem, proving it, replaying a counterexample, and computing the hashes. When the proof leaves goals open, `ratsol-core` also asks a solver, `cvc5`, for a counterexample, if `ratsol-cli` gives it one. `ratsol-core` writes the result as JSON. `ratsol-cli` prints it as is (`--json`) or renders it for a person, and never changes it.

| File | What it describes |
|---|---|
| [`verify-result.v1.schema.json`](verify-result.v1.schema.json) | The result of verifying one contract against one specification ([JSON Schema](https://json-schema.org/) 2020-12), the version `ratsol-core` writes |
| [`verify-result.v0.schema.json`](verify-result.v0.schema.json) | Version 0 of the result, kept for results written before version 1 (ratsol-cli reads version 1 only) |

## The skeleton of a specification

`ratsol-core spec-new` takes `solc`'s output and the name of the contract, and writes a JSON object with three fields. It has no schema file and no version.

| Field | Meaning |
|---|---|
| `text` | The skeleton specification, or `null` if there is none |
| `status` | `null` if there is a skeleton, else `ERROR` or `UNSUPPORTED`, with the meaning they have for a verification |
| `reason` | `null` if there is a skeleton, else why there is none |

## Versions

`schemaVersion` names the version of the schema a result follows. Version 1 adds the status `DISPROVED` and a counterexample to each function; version 0 is the first one. Both may still change before a stable release. A new field can be added without a new version. Removing a field, renaming one or changing its meaning needs a new version.

## The verification result, version 1

### `status`

| Status | Meaning |
|---|---|
| `PROVED` | The Lean kernel accepted the theorem below and, for a specification with an invariant, the one about the [deployment](#deployment), each proof depends on the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), Lean exited with code 0, every function of the specification was proved, and `leanchecker` accepted the proof when it replayed it through the kernel in a process that does not load the SMT solver's library. |
| `DISPROVED` | The theorem was not proved, and a function of the specification has a counterexample: a call that `ratsol-core` replayed on the semantics and found to break the function's statement (see [Counterexamples](#counterexamples)). |
| `UNKNOWN` | The theorem was neither proved nor disproved: goals were left open and no counterexample was found (the reason then says, for each function, why the SMT solver did not close its goals), the proof ran out of heartbeats, Lean failed, or `leanchecker` did not accept the proof. Also when every function was proved but the specification has an invariant that the deployment is not proved to establish. This says nothing either way about whether the contract meets its specification. |
| `UNSUPPORTED` | The contract or its Yul is outside the supported subset, for example a type the subset does not have, a library, a `fallback` that takes the calldata as a parameter, code that reads `msg.data`, inline assembly that sets a calldata variable, that ends a deployment with `return` or `stop`, or that reads bytes after the constructor's arguments if there is an invariant, a loop, recursion, a Yul builtin the parser does not read, or one that depends on what the model leaves out, such as the block's timestamp, a balance or a call to another contract. The released version also reports a contract that inherits from another, or has `receive` or `fallback`, as `UNSUPPORTED`; the next one supports them. The reason names it, with its file and line if they are known. |
| `ERROR` | The input cannot be verified as given: `solc` reported errors, the contract was compiled with another compiler version or settings, the specification does not check against the contract, Lean's storage layout or selectors differ from `solc`'s, or a file cannot be read. |

`reason` says why the status is not `PROVED`, for a person to read. It is `null` exactly when the status is `PROVED`.

### What is proved

For a `PROVED` result, `theorem.statement` is `Ratsol.Spec.Verified` applied to three things: the contract's interface (its name, state variables and selectors), `solc`'s `irOptimized` output for the contract, and the specification text. The theorem says that the runtime code the Yul parser reads from that text meets every function of the specification. For each function:

- under its `requires`, a call reverts when `reverts_if` holds;
- when `reverts_if` does not hold, the call ends normally, returns its values if the function has any, and `ensures` holds.

This covers every storage, caller, `msg.value` and well-encoded argument. A specification over a contract with a mapping adds one hypothesis: keccak256 does not collide on the storage slots of the mapping keys the theorem names, and the slots of two structs in a mapping do not overlap.

The theorem is about the two texts as `ratsol-core` received them. `hashes.yul` and `hashes.specification` are the SHA-256 hashes of exactly those bytes.

### `hashes`

All hashes are lowercase hexadecimal without a prefix:

- `specification.sha256`: the specification file's bytes;
- `yul.sha256`: the UTF-8 bytes of `irOptimized`;
- `creationBytecode.keccak256` and `runtimeBytecode.keccak256`: `evm.bytecode.object` and `evm.deployedBytecode.object`, decoded from hexadecimal. The runtime hash is the code hash (`EXTCODEHASH`) of the deployed contract.

The Yul and the bytecode come from one `solc` run. That is what ties the proof to the bytecode, and it is listed under `trusted` until a later version proves the bytecode itself.

### `functions`

There is one entry per function of the specification, in the order written. `status` is `proved`, `open` or `notTried`. `notTried` means the function was not attempted because an earlier function ran out of heartbeats.

For an `open` function, `open` lists each half of its statement that is not proved, under `requirement`, with the goals Lean left open on it, one per path through the code: those that neither symbolic execution nor the SMT solver closed (see [Closing open goals with an SMT solver](../docs/VERIFYING.md#closing-open-goals-with-an-smt-solver)). A goal whose conclusion is `False` describes a call on which the contract does not do what the specification asks, if all its hypotheses can hold. `error` gives the error the function's proof stopped with, if it stopped with one. `counterexample` is a call that breaks the function's statement, or `null`.

### `deployment`

For a specification with an invariant, the theorem above says that every function keeps the invariant. `deployment` is the result of a second proof, that the deployment establishes it. `theorem.statement` is `Ratsol.Spec.DeploymentEstablishes` applied to the contract's interface, the types of the constructor's parameters, `irOptimized`, the creation and runtime bytecode, and the specification text. It says that for every caller, `msg.value` and constructor argument, the creation code ends normally or reverts, and if it ends normally, the invariant holds of the storage it leaves, with the ghost variables at their initial values. For a contract with a mapping, it has the same hypothesis on keccak256 as the functions' theorem. Together the two theorems say that the invariant holds after the deployment and after every specified call.

| `status` | Meaning |
|---|---|
| `proved` | Lean proved the statement |
| `open` | It is not proved: `open` lists each part of the statement with goals left open, as for a function, and `error` gives the error the proof stopped with, if it stopped with one. |
| `notTried` | A constructor parameter has a type outside the supported subset, such as a `string`, so there is no statement; `error` says which |

`deployment` is `null` if the specification has no invariant, or if Lean stopped before it got to the proof. No counterexample is looked for: a constructor that breaks the invariant gives `UNKNOWN`. The field was added to version 1 later, so a result written before does not have it.

The theorem does not say that the creation code returns the runtime bytecode, nor that some deployment succeeds: a constructor that always reverts establishes any invariant.

### Counterexamples

For each open goal, `vc_meets` writes an SMT-LIB query whose models are calls that may break the statement. `ratsol-core` gives each query to `cvc5`, reads the call from the model and replays it: it runs the call on the semantics from the storage the model gives, and evaluates the specification on it. Only a call the replay finds in violation is reported, and Lean proves that such a call refutes the function's statement (`Ratsol.Replay.replay_violated`), under the same keccak256 hypothesis as the theorem. The solver is not trusted: a wrong model is a call the replay does not confirm.

A counterexample gives:

- `requirement`: the half of the statement the call breaks, as in `open`;
- `violation`: how, such as `reverts_if holds, but the call did not revert`;
- `caller`, `value` and `args`: the call, each argument with its name, type and value (an address or a `bytesN` in hexadecimal, a `bool` as `true` or `false`, an integer in decimal, with a minus sign if it is negative);
- `calldata`: the calldata of a call that runs `receive` or `fallback`, in hexadecimal; `null` for a function, whose calldata is its selector and `args`. The field was added to version 1 later, and is not in a release yet, so a result written before does not have it;
- `storage`: the words of the storage before the call, by `slot`, or by `mapping` slot and `key` for a mapping entry (the word is in the slot keccak256 gives for them); every other slot holds 0. For a struct in a mapping, `offset` is how many slots after that one the word is, if it is not in the first. For an entry of a mapping inside a mapping, `mapping` is the slot of the inner mapping, which keccak256 gives for the outer key; the outer key is in `witnesses`, unless the counterexample shows it otherwise, as the caller or an argument, say. A word is the number its 256 bits write, so a negative `int256` in it is that number plus `2^256`. Numbers that may not fit in a JSON number are decimal strings;
- `witnesses`: the other values a `forall` over a large type was tried on, as decimal strings (for `intN`, the number its `N` bits write);
- `revertData`: the revert data, if the call reverted (`0x` after `invalid`);
- `ghosts`: the ghost variables' values before the call, by `name`, as decimal strings (empty for a specification without ghost variables). A sum over a mapping in an invariant is the sum of the entries in `storage`: entries the solver did not read but the sum needs are added for addresses the call does not use.
- `address`: the contract's address, only if its code or the specification reads `address(this)`;
- `immutables`: the values of the contract's immutables, each with its name, type and value as in `args`, only for a contract that has any.

The last two were added to version 1 later, and are in no release yet.

A `forall` over a large type, such as every address, is checked on the values the call mentions (its caller, its arguments, the keys of its storage, including those whose word is 0) and on the witnesses the solver gives; `witnesses` lists those the rest of the counterexample does not show: a call on which it fails for one of them is a counterexample, and a call on which it cannot be decided is none.

### `trusted`

`trusted` lists what a `PROVED` result relies on without proof: the specification itself, the pinned semantics, the parser and the translation of specifications, the ABI and storage layout rules, `ratsol-core` itself, the Lean kernel, the keccak256 hypothesis, the absence of gas, `solc`'s translation of Yul into bytecode, that the Yul and the bytecode come from one `solc` run, and that the creation code returns the runtime bytecode, with the immutables' values in it. [`docs/TRUSTED-BASE.md`](../docs/TRUSTED-BASE.md) explains each of them, how it is checked, and what the theorem does not cover. With a `deployment`, it also lists what that theorem adds: `ratsol-core`'s reading of the bytecode and the constructor's parameters, and its own keccak256 hypothesis and axioms.

For a `DISPROVED` result it lists what the counterexample relies on instead: the same, except that the Lean kernel checks no theorem about the contract (it checked `Ratsol.Replay.replay_violated` when ratsol-lean was built), and `ratsol-core` is trusted to compute the replay, keccak256 included, as Lean defines it. The solver is not trusted.
