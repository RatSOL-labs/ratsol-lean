# Schemas

The data contract between ratsol-lean and [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli).

`ratsol-cli` compiles the contract with `solc` and hands the raw inputs to `lake exe ratsol-core`, run from this repository:

- `solc`'s standard JSON output, unchanged;
- the specification file, unchanged;
- the name of the contract.

Everything that decides what is proved happens in Lean: reading the output, checking the specification, stating the theorem, proving it, and computing the hashes. `ratsol-core` writes the result as JSON. `ratsol-cli` prints it as is (`--json`) or renders it for a person, and never changes it.

| File | What it describes |
|---|---|
| [`verify-result.v0.schema.json`](verify-result.v0.schema.json) | The result of verifying one contract against one specification ([JSON Schema](https://json-schema.org/) 2020-12) |

## Versions

`schemaVersion` names the version of the schema a result follows. Version 0 is the first one, and it may still change before a stable release. A new field can be added without a new version. Removing a field, renaming one or changing its meaning needs a new version.

## The verification result, version 0

### `status`

| Status | Meaning |
|---|---|
| `PROVED` | The Lean kernel accepted the theorem below, its proof depends on the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), Lean exited with code 0, and every function of the specification was proved. |
| `UNKNOWN` | The theorem was not proved: goals were left open, the proof ran out of heartbeats, or Lean failed. This says nothing either way about whether the contract meets its specification. |
| `UNSUPPORTED` | The contract or its Yul is outside the supported subset, for example a base contract, a type the subset does not have, a library, or a Yul builtin the parser does not read. |
| `ERROR` | The input cannot be verified as given: `solc` reported errors, the contract was compiled with another compiler version or settings, the specification does not check against the contract, Lean's storage layout or selectors differ from `solc`'s, or a file cannot be read. |

`reason` says why the status is not `PROVED`, for a person to read. It is `null` exactly when the status is `PROVED`.

### What is proved

For a `PROVED` result, `theorem.statement` is `Ratsol.Spec.Verified` applied to three things: the contract's interface (its name, state variables and selectors), `solc`'s `irOptimized` output for the contract, and the specification text. The theorem says that the runtime code the Yul parser reads from that text meets every function of the specification. For each function:

- under its `requires`, a call reverts when `reverts_if` holds;
- when `reverts_if` does not hold, the call ends normally, returns a value if the function has one, and `ensures` holds.

This covers every storage, caller, `msg.value` and well-encoded argument. A specification over a contract with a mapping adds one hypothesis: keccak256 does not collide on the storage slots of the mapping keys the theorem names.

The theorem is about the two texts as `ratsol-core` received them. `hashes.yul` and `hashes.specification` are the SHA-256 hashes of exactly those bytes.

### `hashes`

All hashes are lowercase hexadecimal without a prefix:

- `specification.sha256`: the specification file's bytes;
- `yul.sha256`: the UTF-8 bytes of `irOptimized`;
- `creationBytecode.keccak256` and `runtimeBytecode.keccak256`: `evm.bytecode.object` and `evm.deployedBytecode.object`, decoded from hexadecimal. The runtime hash is the code hash (`EXTCODEHASH`) of the deployed contract.

The Yul and the bytecode come from one `solc` run. That is what ties the proof to the bytecode, and it is listed under `trusted` until a later version proves the bytecode itself.

### `functions`

There is one entry per function of the specification, in the order written. `status` is `proved`, `open` or `notTried`. `notTried` means the function was not attempted because an earlier function ran out of heartbeats.

For an `open` function, `open` lists each half of its statement that is not proved, under `requirement`, with the goals Lean left open on it, one per path through the code. A goal whose conclusion is `False` describes a call on which the contract does not do what the specification asks, if all its hypotheses can hold. `error` gives the error the function's proof stopped with, if it stopped with one.

### `trusted`

`trusted` lists what a `PROVED` result relies on without proof: the specification itself, the pinned semantics, the parser and the translation of specifications, the ABI and storage layout rules, `ratsol-core` itself, the Lean kernel, the keccak256 hypothesis, the absence of gas, `solc`'s translation of Yul into bytecode, and that the Yul and the bytecode come from one `solc` run.
