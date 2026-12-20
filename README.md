# ratsol-lean

The trusted core of Ratsol, written in Lean 4.

Ratsol aims to give Solidity smart contracts, including contracts written by AI, a machine-checked proof that they meet their specification. It verifies the Yul IR that `solc` produces (via-IR pipeline), without a new programming language and without replacing `solc`.

> **Status:** early design. Nothing here is functional yet.

## What lives here

Everything that decides *what is proved* lives in Lean, so that every `PROVED` result is a Lean theorem accepted by the Lean kernel.

| Path | Purpose |
|---|---|
| `Ratsol/Yul/` | Parser from `solc`'s Yul text to a Lean AST, and the bridge to the Yul/EVM semantics ([RatSOL-labs/EVMYulLean](https://github.com/RatSOL-labs/EVMYulLean), a pinned fork of Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) taken from Apache-2.0 commit `047f630`) |
| `Ratsol/Abi/` | ABI encoding for the supported subset (function selectors, static argument encoding), cross-checked against `solc` |
| `Ratsol/Layout/` | Solidity storage layout rules, cross-checked against `solc`'s storage layout, and per-compilation getter lemmas |
| `Ratsol/Spec/` | Translation of the specification language into Lean theorem statements |
| `Ratsol/Ghost/` | Ghost variables (functions of state, and per-transaction ghosts) and their lemma library |
| `Ratsol/VC/` | Verification condition generation and proof automation, including reconstruction of solver proofs |
| `Ratsol/Replay/` | Concrete replay of counterexamples on the executable semantics |
| `schema/` | The data contract between the Rust CLI (`ratsol-cli`) and this core: inputs it accepts and results it returns |
| `test/` | Tests |

## Related repositories

- [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli): thin Rust layer (CLI, `solc` and solver invocation, reports).
- [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples): example contracts, specifications, and intentionally buggy variants.
