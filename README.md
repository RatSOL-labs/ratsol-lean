# ratsol-lean

The trusted core of Ratsol, written in Lean 4.

Ratsol aims to give Solidity smart contracts, including contracts written by AI, a machine-checked proof that they meet their specification. It verifies the Yul IR that `solc` produces (via-IR pipeline), without a new programming language and without replacing `solc`.

> **Status:** early. There is no CLI or specification language yet. What works today: the Yul semantics dependency, a `yul_exec` tactic for symbolic execution, an axiom-policy checker, and machine-checked proofs about the Owner example's whole runtime dispatcher, with symbolic storage and caller (see below).

## What lives here

Everything that decides *what is proved* lives in Lean, so that every `PROVED` result is a Lean theorem accepted by the Lean kernel.

| Path | Purpose |
|---|---|
| `Ratsol/Yul/` | Parser from `solc`'s Yul text to a Lean AST, and the bridge to the Yul/EVM semantics ([RatSOL-labs/EVMYulLean](https://github.com/RatSOL-labs/EVMYulLean), a pinned fork of Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) taken from Apache-2.0 commit `047f630`, with two fixes, zero padding the Lean kernel can evaluate and `switch` running only the matching case, and ported to Lean v4.37.1) |
| `Ratsol/Abi/` | ABI encoding for the supported subset (function selectors, static argument encoding), cross-checked against `solc` |
| `Ratsol/Layout/` | Solidity storage layout rules, cross-checked against `solc`'s storage layout, and per-compilation getter lemmas |
| `Ratsol/Spec/` | Translation of the specification language into Lean theorem statements |
| `Ratsol/Ghost/` | Ghost variables (functions of state, and per-transaction ghosts) and their lemma library |
| `Ratsol/VC/` | Verification condition generation and proof automation, including reconstruction of solver proofs |
| `Ratsol/Replay/` | Concrete replay of counterexamples on the executable semantics |
| `schema/` | The data contract between the Rust CLI (`ratsol-cli`) and this core: inputs it accepts and results it returns |
| `test/` | Tests |

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in `lean-toolchain` (v4.37.1, matching the semantics dependency).

```bash
lake exe cache get       # first time only: downloads the Mathlib build cache (dependencies are pinned in lake-manifest.json)
lake build               # builds the library and checks every proof in test/
lake exe ownerScenarios     # runs the Owner example's concrete scenarios
lake exe receiverScenarios  # runs the Receiver example's concrete scenarios
./difftest/run.sh           # differential test against the EVM (also needs Foundry and solc 0.8.26)
```

`lake build` fails if any proof stops checking or if a theorem marked with `#assert_proved` depends on an axiom outside the policy below.

## Axiom policy

A result counts as `PROVED` only if the theorem depends on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. `sorryAx` and native evaluation (which trusts the Lean compiler) are rejected: `native_decide` and `bv_decide` record it as an auxiliary axiom added for each use (older Lean versions used `Lean.ofReduceBool`). `Ratsol/Axioms.lean` enforces this with `#assert_proved`, and `test/RatsolTest/AxiomPolicy.lean` checks that it really rejects `sorry`, `native_decide` and `bv_decide`.

## What exists today

| File | Content |
|---|---|
| `Ratsol/Axioms.lean` | `#assert_proved`: fails the build unless a theorem satisfies the axiom policy |
| `Ratsol/Yul/StepLemmas.lean` | One `rfl` lemma per supported opcode, unfolding EVMYulLean's `step` |
| `Ratsol/Yul/UInt256.lean` | `simp` lemmas that evaluate `UInt256` operations on literals (comparisons, shifts, bitwise, add, sub, signed less-than) |
| `Ratsol/Abi/Calldata.lean` | Static ABI calldata (`calldataOf`) and what a dispatcher reads from it for any argument: `calldatasize`, `calldataload(4)`, and the selector of any calldata of at least 4 bytes |
| `Ratsol/Yul/Storage.lean` | `Std.TransCmp` for the storage and account map comparators, so `simp` can read a slot back after `sstore` on symbolic storage; reading a slot after `sstore` of 0 (which erases it) |
| `Ratsol/Yul/Memory.lean` | The return data of `mstore` followed by `return`: a word written to memory reads back as the same word |
| `Ratsol/Yul/Exec.lean` | `yul_exec` and `yul_exec [extra lemmas]`: one `simp` call that unfolds the interpreter and state operations |
| `test/RatsolTest/Semantics/Switch.lean` | Regression proofs for the `switch` fix |
| `test/RatsolTest/Semantics/Jumps.lean` | Regression proofs: a block stops after `break`, `continue` and `leave`, and a `switch` without `default` that matches nothing falls through |
| `test/RatsolTest/Owner/Code.lean` | Owner's runtime Yul (and a mutant without the access check) plus a transaction harness |
| `test/RatsolTest/Owner/Scenarios.lean` | Seven concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Owner/AccessCheck.lean`, `AccessCheckAny.lean` | Proofs about the access-check fragment alone |
| `test/RatsolTest/Owner/Dispatcher.lean` | Proofs about the whole runtime dispatcher (see below) |
| `test/RatsolTest/Receiver/Code.lean`, `Scenarios.lean` | Runtime Yul of the Receiver example (`receive` and `fallback`) and its mutant, and eight concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Diff/` | The EVMYulLean side of the differential test: Yul programs with their source text (`<yul ... >`), and `lake exe yulDiff` |
| `difftest/` | The EVM side of the differential test (see below) |
| `scripts/check_yul.py` | Checks that the Owner and Receiver Yul in Lean is token-for-token identical to `solc`'s output in `ratsol-examples` (after the documented manual edits) |

### Owner: proofs about the whole dispatcher

`test/RatsolTest/Owner/Dispatcher.lean` runs Owner's complete runtime Yul: selector switch, `callvalue` check, ABI decoding with its bounds and address checks, the access check, the storage update, and `return`. The contract's storage, the caller, the `setOwner` argument and `msg.value` are **symbolic**: the owner is whatever address sits in the low 160 bits of slot 0, and the upper 96 bits can be anything. The calldata is read through general ABI lemmas (`Ratsol/Abi/Calldata.lean`), not values computed for one input.

- `dispatcherNonOwnerReverts`: every caller other than the stored owner gets `Revert`, for any argument word and any `msg.value`.
- `dispatcherOwnerSets`: when the stored owner calls with `msg.value = 0` and any clean address `n` (including 0, where `sstore` may erase the slot), the call succeeds and the stored owner becomes `n`. `dispatcherOwnerSetsSlot` gives the whole of slot 0: the old upper 96 bits are kept.
- `dispatcherValueReverts`: a `setOwner` call with any non-zero `msg.value` reverts, since it is not payable.
- `dispatcherDirtyAddressReverts`: an argument word with a bit set above bit 159 reverts, even for the owner.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts`: calldata shorter than 4 bytes, or with a selector the contract does not have, reverts (any caller, value and bytes).
- `dispatcherOwnerGetter`: the getter `owner()` with `msg.value = 0` returns exactly the 32-byte encoding of the stored owner, for any caller (the return data is read through `mstore` and `return`, `Ratsol/Yul/Memory.lean`). `dispatcherGetterValueReverts`: with a non-zero `msg.value` it reverts.
- Control `mutantDispatcherAnyoneSets`: in the mutant without the check, **any** caller sets the owner to any clean `n`. So `dispatcherNonOwnerReverts` depends on the check in the code; it is not true for trivial reasons.

The fragment proofs (`AccessCheck*.lean`) cover the same check in isolation, with the controls `ownerPassesAny` and `mutantNonOwnerPasses`.

Limits, stated plainly:
- The fuel is fixed at 100.
- The Yul was pasted by hand because there is no Yul parser yet (`scripts/check_yul.py ../ratsol-examples` confirms it still matches `solc`).
- The example is compiled with `solc` 0.8.26. The MVP will pin one exact version, at least 0.8.30, and regenerate the Yul.
- The proofs trust the semantics in the EVMYulLean fork. Writing them found one bug there (`switch` with a reverting `default`), fixed since tag `ratsol-v0.2`; testing the semantics found more (see below).

## Testing the semantics

Every proof here is only as good as the Yul semantics it runs on, so the semantics is tested against the EVM.

**Differential test.** `difftest/run.sh` runs 43 small Yul programs on both sides and compares status, return data and storage:

1. `lake exe yulDiff` runs each program (`test/RatsolTest/Diff/`) on EVMYulLean and prints, as JSON, the program's source text, the transaction and the outcome. The programs are written with `<yul ... >`, which keeps the exact text the AST was elaborated from, so a mistake in the translation from text to AST is caught too.
2. `difftest/gen.py` compiles each text with the pinned `solc` (strict assembly, `cancun`, no optimizer) and writes one Foundry test per program.
3. `forge test` runs the bytecode on the EVM with the same storage, caller, value and calldata, and fails on any difference. Storage slots the EVM writes, or that were set before the call, must hold 0 unless EVMYulLean lists them. Revert data is not compared, because EVMYulLean does not model it.

The programs cover the patterns in `solc`'s output: `switch` with and without `default` (also inside loops), `for` with `break` and `continue`, `leave`, functions with several return values, recursion, right-to-left argument evaluation, arithmetic and bit operations at their edge cases, memory, calldata, storage, transient storage, `keccak256`, and the call environment.

On the fork at `ratsol-v0.3`, 8 of the 43 programs disagreed with the EVM. They exposed three bugs, all fixed in the fork: statements after `break`, `continue` or `leave` still ran (and a later `sstore` failed with `StaticModeViolation`), the `<s ... >` notation gave a `switch` without `default` the default `{ break }`, and the notation did not know `stop`, `mstore8`, `tload`, `tstore` and other builtins. The fork's `docs/INTERPRETER-REVIEW.md` describes them and the rest of a review of the interpreter.

**Receiver example.** `solc` places `receive` and `fallback` after the selector `switch`, which has no `default`: exactly the path of those bugs. `lake exe receiverScenarios` runs the same eight scenarios as the Foundry tests in `ratsol-examples`; on `ratsol-v0.3` only 2 of them passed.

## Related repositories

- [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli): thin Rust layer (CLI, `solc` and solver invocation, reports).
- [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples): example contracts, specifications, and intentionally buggy variants.
