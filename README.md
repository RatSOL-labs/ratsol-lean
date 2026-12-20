# ratsol-lean

The trusted core of Ratsol, written in Lean 4.

Ratsol aims to give Solidity smart contracts, including contracts written by AI, a machine-checked proof that they meet their specification. It verifies the Yul IR that `solc` produces (via-IR pipeline), without a new programming language and without replacing `solc`.

> **Status:** early. There is no CLI or specification language yet. What works today: the Yul semantics dependency, per-opcode lemmas and a `yul_exec` tactic for symbolic execution, an axiom-policy checker, and a first machine-checked proof on the Owner example (see below).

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

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in `lean-toolchain` (v4.22.0, matching the semantics dependency).

```bash
lake exe cache get       # first time only: downloads the Mathlib build cache (dependencies are pinned in lake-manifest.json)
lake build               # builds the library and checks every proof in test/
lake exe ownerScenarios  # runs the Owner example's concrete scenarios
```

`lake build` fails if any proof stops checking or if a theorem marked with `#assert_proved` depends on an axiom outside the policy below.

## Axiom policy

A result counts as `PROVED` only if the theorem depends on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. `sorryAx` and `Lean.ofReduceBool` (native evaluation, used by `native_decide` and `bv_decide`, which trusts the Lean compiler) are rejected. `Ratsol/Axioms.lean` enforces this with `#assert_proved`, and `test/RatsolTest/AxiomPolicy.lean` checks that it really rejects both.

## What exists today

| File | Content |
|---|---|
| `Ratsol/Axioms.lean` | `#assert_proved`: fails the build unless a theorem satisfies the axiom policy |
| `Ratsol/Yul/StepLemmas.lean` | One `rfl` lemma per supported opcode, unfolding EVMYulLean's `step` |
| `Ratsol/Yul/Exec.lean` | `yul_exec`: unfolds the interpreter and state operations for symbolic execution of straight-line fragments |
| `test/RatsolTest/Owner/Code.lean` | Owner's runtime Yul (and a mutant without the access check) plus a transaction harness |
| `test/RatsolTest/Owner/Scenarios.lean` | Seven concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Owner/AccessCheck.lean` | `accessCheckReverts` and two controls (see below) |
| `scripts/check_owner_yul.py` | Checks that the Owner Yul in Lean is token-for-token identical to `solc`'s output in `ratsol-examples` (after the documented manual edits) |

### First proof: Owner's access check

`accessCheckReverts` proves that for **every** caller whose address differs from the stored owner, the access-check fragment of `setOwner` ends in `Revert`. Two controls prove the opposite outcomes, so the theorem cannot hold vacuously:

- `ownerPasses`: when the caller is the owner, the fragment does not revert;
- `mutantNonOwnerPasses`: in a mutant without the check, no caller reverts.

Limits, stated plainly: only the caller is symbolic (storage, calldata, value and fuel are concrete), the proof covers a fragment rather than the whole dispatcher, and the Yul was pasted by hand because there is no Yul parser yet (`scripts/check_owner_yul.py ../ratsol-examples` confirms it still matches `solc`). The example is compiled with `solc` 0.8.26; the MVP will pin one exact version, at least 0.8.30, and regenerate the Yul.

## Related repositories

- [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli): thin Rust layer (CLI, `solc` and solver invocation, reports).
- [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples): example contracts, specifications, and intentionally buggy variants.
