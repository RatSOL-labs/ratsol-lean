# ratsol-lean

The trusted core of Ratsol, written in Lean 4.

Ratsol aims to give Solidity smart contracts, including contracts written by AI, a machine-checked proof that they meet their specification. It verifies the Yul IR that `solc` produces (via-IR pipeline), without a new programming language and without replacing `solc`.

> **Status:** early. There is no CLI or specification language yet. What works today: the Yul semantics dependency, a Yul parser that reads `solc`'s output, a `yul_exec` tactic for symbolic execution, an axiom-policy checker, and machine-checked proofs about the whole runtime dispatcher of three examples, Owner, Vault (a mapping, so storage slots computed with keccak256, and an addition checked for overflow) and Tally (Yul functions, including an early return with `leave`), with symbolic storage and caller (see below).

## What lives here

Everything that decides *what is proved* lives in Lean, so that every `PROVED` result is a Lean theorem accepted by the Lean kernel.

| Path | Purpose |
|---|---|
| `Ratsol/Yul/` | Parser from `solc`'s Yul text to a Lean AST, and the bridge to the Yul/EVM semantics ([RatSOL-labs/EVMYulLean](https://github.com/RatSOL-labs/EVMYulLean), a pinned fork of Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) taken from Apache-2.0 commit `047f630`, pinned at tag `ratsol-v0.4`: ported to Lean v4.37.1, with zero padding the Lean kernel can evaluate and the semantics fixes listed in `lakefile.lean`) |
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
lake exe vaultScenarios     # runs the Vault example's concrete scenarios
lake exe tallyScenarios     # runs the Tally example's concrete scenarios
./difftest/run.sh           # differential test against the EVM (also needs Foundry and solc 0.8.39)
python3 scripts/check_yul.py ../ratsol-examples  # checks the Yul snapshots against solc (needs Foundry)
```

`lake build` fails if any proof stops checking or if a theorem marked with `#assert_proved` depends on an axiom outside the policy below.

## Axiom policy

A result counts as `PROVED` only if the theorem depends on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. `sorryAx` and native evaluation (which trusts the Lean compiler) are rejected: `native_decide` and `bv_decide` record it as an auxiliary axiom added for each use (older Lean versions used `Lean.ofReduceBool`). `Ratsol/Axioms.lean` enforces this with `#assert_proved`, and `test/RatsolTest/AxiomPolicy.lean` checks that it really rejects `sorry`, `native_decide` and `bv_decide`.

## What exists today

| File | Content |
|---|---|
| `Ratsol/Axioms.lean` | `#assert_proved`: fails the build unless a theorem satisfies the axiom policy |
| `Ratsol/Yul/StepLemmas.lean` | One `rfl` lemma per supported opcode, unfolding EVMYulLean's `step` |
| `Ratsol/Yul/UInt256.lean` | `simp` lemmas that evaluate `UInt256` operations on literals (comparisons, shifts, bitwise, add, sub, signed less-than), and small facts about words (`ofNat_toNat`, `sub_mod`) |
| `Ratsol/Abi/Panic.lean` | `panicData code`, the ABI encoding of the error `Panic(uint256)` that `solc`'s checks revert with, and `panic_H_return`: after `solc`'s panic writes (`mstore(0, shl(224, 0x4e487b71))`, `mstore(4, code)`), `revert(0, 0x24)` returns exactly `panicData code`, whatever memory held before |
| `Ratsol/Abi/Calldata.lean` | Static ABI calldata (`calldataOf`) and what a dispatcher reads from it for any argument: `calldatasize`, `calldataload(4)`, and the selector of any calldata of at least 4 bytes; the result of `solc`'s check that an address argument is clean |
| `Ratsol/Yul/Storage.lean` | `Std.TransCmp` for the storage and account map comparators, so `simp` can read a slot back after `sstore` on symbolic storage; reading the same slot or any other slot after `sstore` of 0 (which erases the slot); `sstore` keeps the account's code, so Yul functions are still found after a write |
| `Ratsol/Yul/Memory.lean` | The return data of `mstore` followed by `return`: a word written to memory reads back as the same word. The bytes `keccak256(0, 64)` hashes after `mstore(0, k)` and `mstore(32, p)`, the way `solc` computes a mapping slot. The bytes of any memory after `mstore(p, v)` at any offset (`mstore_toList`). `mload(64)` reads back the free memory pointer every call sets first (`lookupMemory_free_pointer`) |
| `Ratsol/Yul/Checked.lean` | Checked arithmetic: `solc`'s overflow check for `x + y` (`gt(x, add(x, y))`) fires exactly when the sum does not fit in 256 bits; `solc`'s panic block as statements (`panicBlock`), and what running it does (`exec_panicStores`, `exec_panicBlock`) |
| `Ratsol/Layout/Mapping.lean` | `mappingSlot p k`, the slot of `m[k]` for a mapping at slot `p`, and `MappingSlotsInjective`, the collision freedom of keccak256 that proofs about mappings take as a hypothesis (see "Assumption: keccak256" below), and what it gives for address keys: different addresses have different slots (`addr_ne`), none of them a static slot (`ne_static`) |
| `Ratsol/Yul/Exec.lean` | `yul_exec` and `yul_exec [extra lemmas]`: one `simp` call that unfolds the interpreter and state operations, calls of Yul functions included; `mapping_exec`, the same with the memory and `keccak256` lemmas for mapping slots |
| `Ratsol/Yul/Cst.lean`, `Lexer.lean`, `Parser.lean` | The Yul parser: `solc`'s Yul text (code blocks and the `object` notation) to a syntax tree that keeps everything the text says (see "Reading `solc`'s Yul" below) |
| `Ratsol/Yul/Print.lean`, `RoundTrip.lean` | The tree printed back as Yul; `readBlock` and `readObject` parse and check that the tree prints back as the text |
| `Ratsol/Yul/Lower.lean` | From the tree to EVMYulLean's AST; `readRuntime` goes from `irOptimized` text to the runtime `YulContract` |
| `Ratsol/Yul/Elab.lean` | `yul_runtime%`: defines a contract from `solc`'s output while elaborating |
| `Ratsol/Tactic/KernelRfl.lean` | `kernel_rfl`: an equality checked by the kernel alone, for claims such as "the parser reads this text as this contract" |
| `Ratsol/Yul/Harness.lean` | `txStateWith`: the state for one call to a contract at `contractAddr`, with any storage, caller, value and calldata; `callReverted`, `returnData`, `storageAfter` and `slotAfter` read the outcome |
| `test/RatsolTest/Addresses.lean` | `alice` and `bob`, the callers in the concrete scenarios (the same addresses as the Foundry tests) |
| `test/RatsolTest/Semantics/Switch.lean` | Regression proofs for the `switch` fix |
| `test/RatsolTest/Semantics/Jumps.lean` | Regression proofs: a block stops after `break`, `continue` and `leave`, and a `switch` without `default` that matches nothing falls through |
| `test/RatsolTest/Owner/Code.lean` | Owner's runtime Yul (and a mutant without the access check), read from snapshots of `solc`'s output (`Owner.yul`, `OwnerBuggy.yul`), and a concrete version of the transaction harness |
| `test/RatsolTest/Owner/Scenarios.lean` | Seven concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Owner/AccessCheck.lean`, `AccessCheckAny.lean` | Proofs about the access-check fragment alone |
| `test/RatsolTest/Owner/Dispatcher.lean` | Proofs about the whole runtime dispatcher (see below) |
| `test/RatsolTest/Receiver/Code.lean`, `Scenarios.lean` | Runtime Yul of the Receiver example (`receive` and `fallback`) and its mutant, and eight concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Vault/Code.lean`, `Scenarios.lean` | Runtime Yul of the Vault example and its two mutants, and ten concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Vault/Withdraw.lean`, `Deposit.lean`, `Getter.lean`, `Calldata.lean` | Proofs about Vault's whole runtime dispatcher (see below) |
| `test/RatsolTest/Tally/Code.lean`, `Scenarios.lean` | Runtime Yul of the Tally example (with Yul functions) and its mutant, and nine concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Tally/Functions.lean`, `Add.lean`, `Calldata.lean`, `Getters.lean` | Proofs about Tally's Yul functions, called directly, and about its whole runtime dispatcher (see below) |
| `test/RatsolTest/Diff/` | The EVMYulLean side of the differential test: Yul programs with their source text (`<yul ... >`), and `lake exe yulDiff` |
| `difftest/` | The EVM side of the differential test (see below) |
| `test/RatsolTest/Parser/` | Tests of each stage of the parser, and the check that it agrees with EVMYulLean's notation on the 43 differential test programs |
| `scripts/check_yul.py` | Checks that the snapshots of `solc`'s output (`test/RatsolTest/*/*.yul`) are current, byte for byte, against `forge inspect` in `ratsol-examples`; `--update` rewrites them |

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
- The Yul is read from a snapshot of `solc`'s output by the parser, with no manual edits (see "Reading `solc`'s Yul"); `scripts/check_yul.py ../ratsol-examples` confirms the snapshots are current.
- The examples are compiled with `solc` 0.8.39 and `evmVersion` cancun, pinned in `ratsol-examples/foundry.toml`. The EVM version is not `solc`'s default (osaka) because the fork models Cancun. Moving from 0.8.26 changed two things in the Yul: `memoryguard`'s argument is printed in decimal, and the selector guard became `gt(calldatasize(), 3)`. Of the 33 theorems, two broke (the short calldata cases of Owner and Vault), and each fix restated one hypothesis.
- The proofs trust the semantics in the EVMYulLean fork. Writing them found one bug there (`switch` with a reverting `default`), fixed since tag `ratsol-v0.2`; testing the semantics found more (see below).

### Vault: a mapping, and slots computed with keccak256

`src/Vault.sol` in `ratsol-examples` keeps a balance per address in a `mapping(address => uint256)`: `deposit()` adds `msg.value` to the caller's balance, and `withdraw(amount)` checks the balance and subtracts. `withdraw` only debits the ledger; sending ether back would need an external call, which is outside the first supported subset. `solc` stores `balances[a]` at `keccak256(a, 0)` and computes that slot in Yul with `mstore(0, a)`, `mstore(32, 0)`, `keccak256(0, 64)`.

`test/RatsolTest/Vault/Withdraw.lean` runs Vault's whole runtime dispatcher, including both slot computations of `withdraw`, with symbolic storage, caller and amount. The balance of `a` is the word at `mappingSlot 0 a`.

- `withdrawTooMuchReverts`: withdrawing more than the caller's balance reverts, for any `msg.value`. No assumption about keccak256 is needed: the balance is read from the caller's slot, whatever that slot is.
- `withdrawDebits`: withdrawing at most the balance, with `msg.value = 0`, succeeds and lowers the caller's balance by the amount (to 0, an erased slot, when everything is withdrawn).
- `withdrawKeepsOtherSlots`: the same call leaves every other storage slot as it was. No assumption about keccak256 is needed.
- `withdrawKeepsOtherBalances`: the same call leaves every other user's balance as it was. This needs another user's slot to differ from the caller's, so the theorem takes `MappingSlotsInjective 1` as a hypothesis.
- `withdrawValueReverts`: `withdraw` is not payable.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts` (`Calldata.lean`): calldata shorter than 4 bytes, or with a selector that is none of the three functions, reverts (any caller, value and bytes).
- `dispatcherBalancesGetter` (`Getter.lean`): the getter `balances(a)` returns exactly the word at `mappingSlot 0 a`, so the slot the theorems call a balance is the one the contract reports.
- Control `mutantWithdrawTooMuchWraps`: in the mutant without the balance check, withdrawing more than the balance succeeds and the balance wraps around. So `withdrawTooMuchReverts` depends on the check in the code.

`test/RatsolTest/Vault/Deposit.lean` does the same for `deposit`, which is payable and adds with checked arithmetic: `solc` emits `sum := add(balance, callvalue())`, then `if gt(balance, sum)` runs its panic block with code `0x11`. Storage, caller and `msg.value` are symbolic.

- `depositCredits`: when the balance plus `msg.value` fits in 256 bits, the call succeeds and the caller's balance becomes that sum.
- `depositOverflowReverts`: when it does not fit, the call reverts.
- `depositPanicBranch`: the branch taken on overflow is `solc`'s panic block with code `0x11` (checked by the kernel on the code read from `solc`'s output), so by `exec_panicStores` its revert data is the encoding of `Panic(0x11)`. These are two theorems rather than one because the semantics drops revert data: a reverted call's outcome is `Revert`, without the state `revert` read. The Foundry test checks the same revert data on the EVM.
- `depositKeepsOtherSlots` (no assumption about keccak256) and `depositKeepsOtherBalances` (with `MappingSlotsInjective 1`): a successful deposit changes nothing but the caller's balance.
- Control `mutantDepositOverflowWraps`: in `VaultUncheckedDeposit`, whose addition is `unchecked`, an overflowing deposit succeeds and the balance wraps around to the sum minus `2^256`. So `depositOverflowReverts` depends on the check in the code.

Limits, stated plainly: the same as for Owner (fixed fuel, Yul read from a snapshot of one pinned `solc` version). The `withdraw` and `deposit` theorems take well-formed calldata (`calldataOf`): exactly the selector and one word for `withdraw`, exactly the selector for `deposit`; calldata with extra bytes is not covered. `msg.value` ranges over every word, although the total supply of ether keeps a real deposit far from overflowing.

### Tally: Yul functions and `leave`

`src/Tally.sol` in `ratsol-examples` keeps a count per address (`counts`, a mapping at slot 0) and a `total` (slot 1); `add(x)` adds `min(x, cap)` to both (`cap` at slot 2). It is the first example whose runtime code has Yul functions besides the dispatcher: Solidity's `_min` stays a function, `fun_min`, which returns early with `leave`, and both additions call `solc`'s `checked_add_uint256`. `yul_exec` runs such calls: it finds the function in the contract's function table, runs its body in a fresh variable scope, and reads its return variables.

`test/RatsolTest/Tally/Functions.lean` calls the two functions directly with symbolic arguments: `fun_min(a, b)` returns `min a b` (`funMin`; when `a < b` the `leave` ends the function with the value assigned before it), and `checked_add_uint256(a, b)` returns `a + b` when it fits (`checkedAddFits`) and reverts otherwise (`checkedAddOverflowReverts`).

`test/RatsolTest/Tally/Add.lean` runs the whole dispatcher, with symbolic storage, caller and `x`:

- `addCredits`: when neither sum overflows, the caller's count and the total both grow by `min x cap`.
- `addKeepsOtherSlots` (no assumption about keccak256) and `addKeepsOtherCounts` (`MappingSlotsInjective 3`): nothing else changes.
- `addCountOverflowReverts`, `addTotalOverflowReverts`: if either sum would overflow, the call reverts. `checkedAddPanicBranch`: the function that checks is `solc`'s checked addition with the panic block for code `0x11`.
- `addValueReverts`: `add` is not payable.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts` (`Calldata.lean`): calldata shorter than 4 bytes, or with a selector that is none of the four functions, reverts.
- `dispatcherCountsGetter`, `dispatcherTotalGetter`, `dispatcherCapGetter` (`Getters.lean`): each getter returns exactly the word in its slot (`counts(a)` the word at `countSlot a`), so the slots the theorems talk about are the ones the contract reports. `total()` and `cap()` write their result at the free memory pointer, read back with `mload(64)`.
- Control `mutantAddExceedsCap`: in the mutant, whose `_min` returns the larger value, an addition above the cap credits all of `x`. So the cap in `addCredits` comes from `fun_min` in the code.

The total is read after the count is written, so theorems that reach that read take `countSlot caller ≠ 1` as a hypothesis (it follows from `MappingSlotsInjective 3`, `countSlot_ne_total`). Limits: as for Vault (fixed fuel, well-formed calldata, Yul from a snapshot of one pinned `solc` version).

### Assumption: keccak256

The semantics computes keccak256 with a C function that is opaque to the Lean kernel, so a proof knows nothing about its values. Proofs that need different keys to have different slots state what they assume as an explicit hypothesis, `MappingSlotsInjective n` (`Ratsol/Layout/Mapping.lean`): for address keys and mappings at slots below `n`, different (slot, key) pairs give different slots, and none of them is below `n`. No axiom is added, so the axiom policy is unchanged, and every theorem that relies on the assumption says so in its statement.

The hypothesis is restricted on purpose. Stated for all inputs, or for 256-bit keys, it would be false for every function, and a theorem assuming it would hold for no reason. `slotsInjective_satisfiable` proves that some function does have the property as stated. Mappings with `uint256` keys will need a weaker form.

## Reading `solc`'s Yul

The proofs run on the Yul that `solc` actually produced. `Ratsol.Yul.readRuntime` takes `solc`'s `irOptimized` output as text, comments and object notation included, and returns the runtime contract as EVMYulLean's AST, in four steps:

1. **Lex and parse** (`Lexer.lean`, `Parser.lean`) into a syntax tree (`Cst.lean`) that keeps every distinction the text makes: a declaration and an assignment differ, literals keep their spelling, function definitions stay where they are written.
2. **Round trip** (`Print.lean`, `RoundTrip.lean`): the tree is printed again and must equal the text after removing comments and whitespace (one space is kept between two words; string literals stay byte for byte). A parser that dropped, added, reordered or regrouped code fails here.
3. **Pick the runtime object**: the single object nested in the outer one (`C_deployed`).
4. **Lower** (`Lower.lean`) to EVMYulLean's AST: function definitions move to the contract's function table, builtins are resolved with the table of EVMYulLean's own Yul notation, `memoryguard(n)` becomes `n` (it returns its argument), and literals become words (string literals left-aligned, at most 32 bytes).

Any input outside what is supported is an error, never a partial result; lexing and parsing errors give a line and column. Not supported: types on identifiers, non-ASCII bytes outside comments, `for` loops with a non-empty initializer (`solc`'s optimizer moves initializers out of loops), and builtins that EVMYulLean's notation does not name (`create`, `create2`, `datasize`, `dataoffset`, `datacopy`, `setimmutable`, `loadimmutable`, `linkersymbol`, `verbatim`, `pc`, `difficulty`, `clz`). Calls of functions defined nowhere in the code, functions defined twice and duplicate `switch` cases are rejected too. Not checked, as `solc`'s output always gets them right: the number of arguments and return values of calls, and Yul's scoping (a call is accepted if the function is defined anywhere in the code, a variable is not checked to be declared). A builtin the notation names may still be unimplemented in the semantics (`extcodesize`, for example, is an error when run).

**What is checked, and by whom.** Everything above is written with structural recursion, so the Lean kernel can run it. The examples use this:

```lean
def ownerYul : String := include_str "Owner.yul"            -- snapshot of solc's output
def ownerCode : YulContract := yul_runtime% ownerYul        -- the parser, run while elaborating
theorem ownerCode_read : readRuntime ownerYul = .ok ownerCode := by kernel_rfl
```

The theorem is checked by the kernel evaluating the parser on the snapshot, so neither the `yul_runtime%` elaborator nor compiled code is trusted for it. Kernel time grows faster than the text: 1–2 s for each example (2–4 KB), 5 s for a 10 KB `irOptimized` output, and 66 s for a 35 KB unoptimized output with 110 functions. What stays trusted is the parser and the lowering themselves, as definitions. They are cross-checked in two ways: the round trip above covers the parser, and the lowering is compared with EVMYulLean's notation, an independent translation from text to AST, on the six example contracts (their old hand-pasted code, removed now, was equal to the parser's result) and on all 43 differential test programs, which cover loops, `break`, `continue`, `leave` and functions with several return values (`test/RatsolTest/Parser/DiffPrograms.lean`).

Snapshots (`test/RatsolTest/*/*.yul`) are compared with `solc`'s current output by `scripts/check_yul.py`, which is not part of `lake build`. Lake does not see files read with `include_str`, so `lakefile.lean` declares the snapshots as an input of the test library: changing one rebuilds the tests.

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
