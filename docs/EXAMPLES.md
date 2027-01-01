# The proofs of the examples

What is proved about the contracts in [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples), and about four small ones kept here (Events, Emits, Allowances and ZeroAddress). Each is proved to meet its specification by `vc_meets`, with nothing written for the contract. Owner, Vault, Tally, Token and Range also have theorems about their whole runtime dispatcher, written by hand and proved by `vc_prove`.

## How each example is checked

In `test/RatsolTest/<Example>/Spec.lean`:

1. The kernel checks that the translation of the example's specification is exactly a list of
   statements written out in the file, with the same notions as the theorems about the dispatcher
   (`ownerSpec_translate`, ...). A reader can check those statements instead of the translator.
2. Each statement is proved, so the contract meets its specification (`owner_meets`, ...):
   `vc_meets` proves it by symbolic execution, from the specification alone and with no reasoning
   specific to the contract (`<Example>/VC.lean`).
3. The same specification is proved false for each mutant (`ownerBuggy_fails`, ...): it catches
   every bug the mutants were written for.
   Position and ERC20 have no `Spec.lean`: step 2 is all the kernel checks for them, and the replay
   of a call shows that each of their mutants breaks the specification (see [Counterexamples](VERIFYING.md#counterexamples)).
4. For the four specifications with an invariant, a separate theorem proves that the deployment
   establishes it (`vaultDeployEstablishes`, `tallyDeployEstablishes`, `tokenDeployEstablishes`,
   `rangeDeployEstablishes` in `<Example>/Constructor.lean`), stated with `Establishes`: after
   `establishes_goal`, it follows from the storage the deployment leaves and from a deployment
   with a value reverting (`*DeployStorage`, `*DeployValueReverts`, see [Creation code and deployment](DEPLOYMENT.md)). With step 2, the invariant holds after the deployment and after every specified
   call.

| Example | Functions | Mutants that do not meet it |
|---|---|---|
| Owner | `setOwner`, `owner` | OwnerBuggy (no access check) |
| Vault | `deposit`, `withdraw`, `balances`, the ghost variables `deposited` and `withdrawn`, and the invariant `sum(balances) + withdrawn == deposited` | VaultBuggy (no balance check), VaultUncheckedDeposit (deposit can overflow) |
| Tally | `add`, `counts`, `total`, `cap`, and the invariant `sum(counts) == total` | TallyBuggy (adds the larger of `x` and `cap`) |
| Token | `transfer`, `balanceOf`, `totalSupply`, and the invariant `sum(balanceOf) == totalSupply` | TokenBuggy (a transfer to oneself mints) |
| Range | `include`, `setFrozen`, `low`, `high`, `keeper`, `frozen`, and the invariant `low <= high` | RangeBuggy (an `x` inside the range shrinks it) |
| Listing | `raise`, `extend`, `describe`, `isTagged`, `seller`, `price`, `expiry`, `extensions`, `tag`, `terms` | ListingTruncatedPrice (the price wraps around), ListingWrongTag (the tag is taken from the terms) |
| Position | `settle`, `charge`, `moveTick`, `shift`, `pnl`, `tick`, `lower`, `keeper` | PositionBuggy (`settle` ignores a loss) |
| ERC20 | `approve`, `transfer`, `transferFrom`, `balanceOf`, `allowance`, `totalSupply` | ERC20KeepsAllowance (`transferFrom` does not lower the allowance), ERC20UncheckedAllowance (`transferFrom` does not check the allowance), ERC20SilentTransferFrom (`transferFrom` emits no event) |

## The invariants

**Tally's invariant.** Tally's specification states that the counts add up to the total. Each of its
statements assumes the invariant before the call and asks for it after, and `tallyDeployEstablishes`
(`Tally/Constructor.lean`) proves that the deployment establishes it: every count and the total start
at 0 (under `MappingSlotsInjective 3`, no count shares `cap`'s slot). Together they say that the
counts add up to the total after the deployment and after every specified call. `ratsol-core` proves
the deployment part on its own, for any `cap`, and reports Tally as `PROVED` (see [Verifying a contract](VERIFYING.md#verifying-a-contract)).

**Token's invariant.** Token's specification states that the balances add up to the total supply.
Each of its statements assumes the invariant before the call and asks for it after, and
`tokenDeployEstablishes` (`Token/Constructor.lean`) proves that the deployment establishes it: the
deployer holds the whole supply and every other balance is 0 (`balancesAddUp_of_single` in
`Token/Spec.lean`, under `MappingSlotsInjective 2`). Together they say that the balances add up to
the total supply after the deployment and after every specified call. `ratsol-core` proves the
deployment part on its own, for any `supply`, and reports Token as `PROVED`.

**Vault's invariant.** Vault's specification keeps two ghost variables, what was deposited and what
was withdrawn, and states that the balances add up to what was deposited and not withdrawn. Each of
its statements quantifies over the ghost variables' values before the call, assumes the invariant
(`Accounted` in `Vault/Spec.lean`), and asks for it after the call with the values the function's
`update` gives: `deposit` adds `msg.value` to `deposited`, `withdraw` adds `amount` to `withdrawn`.
`vaultDeployEstablishes` (`Vault/Constructor.lean`) proves that the deployment establishes it with
both ghost variables at 0: the deployment leaves the empty storage, where every balance is 0. Vault
has no constructor of its own. `ratsol-core` proves this part on its own and reports Vault as
`PROVED`.

**Range's invariant.** Range's specification states that the range is not empty, `low <= high`,
which `include` needs: from a storage that breaks it, the `assert` can fail
(`includeBrokenRangePanics`). Each of its statements assumes the invariant before the call
(`Ordered` in `Range/Spec.lean`) and asks for it after, and `rangeDeployEstablishes`
(`Range/Constructor.lean`) proves that the deployment establishes it: `low` and `high` both start at
the constructor argument. `ratsol-core` proves the deployment part on its own, for any `start`, and
reports Range as `PROVED`.

## Owner: proofs about the whole dispatcher

`test/RatsolTest/Owner/Dispatcher.lean` runs Owner's complete runtime Yul: selector switch, `callvalue` check, ABI decoding with its bounds and address checks, the access check, the storage update, and `return`. The contract's storage, the caller, the `setOwner` argument and `msg.value` are **symbolic**: the owner is whatever address sits in the low 160 bits of slot 0, and the upper 96 bits can be anything. Every theorem below that runs the code is proved by `vc_prove`, symbolic execution with nothing written for the theorem; `dispatcherNonOwnerReverts` combines three of them.

- `dispatcherNonOwnerReverts`: every caller other than the stored owner gets `Revert`, for any argument word and any `msg.value`.
- `dispatcherOwnerSets`: when the stored owner calls with `msg.value = 0` and any clean address `n` (including 0, where `sstore` may erase the slot), the call succeeds and the stored owner becomes `n`. `dispatcherOwnerSetsSlot` gives the whole of slot 0: the old upper 96 bits are kept.
- `dispatcherValueReverts`: a `setOwner` call with any non-zero `msg.value` reverts, since it is not payable.
- `dispatcherDirtyAddressReverts`: an argument word with a bit set above bit 159 reverts, even for the owner.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts`: calldata shorter than 4 bytes, or with a selector the contract does not have, reverts (any caller, value and bytes).
- `dispatcherOwnerGetter`: the getter `owner()` with `msg.value = 0` returns exactly the 32-byte encoding of the stored owner, for any caller, and leaves the storage as it was (`dispatcherOwnerGetterKeeps`). `dispatcherGetterValueReverts`: with a non-zero `msg.value` it reverts.
- By symbolic execution with no reasoning specific to Owner (`test/RatsolTest/Owner/VC.lean`): `owner_meets` is `by vc_meets`, which states each function's theorem from the specification and proves it, so it rests neither on the theorems above nor on statements written out by hand. The statements of `Spec.lean` are proved by `vc_prove` alone too (`setOwnerAuto`, `ownerGetterAuto`). The file builds in about 10 s, the failing run on the mutant included. On the mutant `vc_meets` fails, and the test checks its report: `setOwner(address)` does not revert for a call with no value from a caller other than the owner.
- Control `mutantDispatcherAnyoneSets`: in the mutant without the check, **any** caller sets the owner to any clean `n`. So `dispatcherNonOwnerReverts` depends on the check in the code; it is not true for trivial reasons.

The fragment proofs (`AccessCheck*.lean`, also by `vc_prove`) cover the same check in isolation, with the controls `ownerPassesAny` and `mutantNonOwnerPasses`.

Limits, stated plainly:
- The fuel is fixed at 100.
- The Yul is read from a snapshot of `solc`'s output by the parser, with no manual edits (see [Reading `solc`'s Yul](READING-SOLC.md#reading-solcs-yul)); `scripts/check_yul.py ../ratsol-examples` confirms the snapshots are current.
- The examples are compiled with `solc` 0.8.39 and `evmVersion` cancun, pinned in `ratsol-examples/foundry.toml`. The EVM version is not `solc`'s default (osaka) because the fork models Cancun. Moving from 0.8.26 changed two things in the Yul: `memoryguard`'s argument is printed in decimal, and the selector guard became `gt(calldatasize(), 3)`. Of the 33 theorems, two broke (the short calldata cases of Owner and Vault), and each fix restated one hypothesis.
- The proofs trust the semantics in the EVMYulLean fork. Writing them found one bug there (`switch` with a reverting `default`), fixed since tag `ratsol-v0.2`; testing the semantics found more (see [TESTING.md](TESTING.md#testing-the-semantics)).

## Vault: a mapping, and slots computed with keccak256

`src/Vault.sol` in `ratsol-examples` keeps a balance per address in a `mapping(address => uint256)`: `deposit()` adds `msg.value` to the caller's balance, and `withdraw(amount)` checks the balance and subtracts. `withdraw` only debits the ledger; sending ether back would need an external call, which is outside the first supported subset. `solc` stores `balances[a]` at `keccak256(a, 0)` and computes that slot in Yul with `mstore(0, a)`, `mstore(32, 0)`, `keccak256(0, 64)`.

`test/RatsolTest/Vault/Withdraw.lean` runs Vault's whole runtime dispatcher, including both slot computations of `withdraw`, with symbolic storage, caller and amount. The balance of `a` is the word at `mappingSlot 0 a`.

- `withdrawTooMuchReverts`: withdrawing more than the caller's balance reverts, for any `msg.value`. No assumption about keccak256 is needed: the balance is read from the caller's slot, whatever that slot is.
- `withdrawDebits`: withdrawing at most the balance, with `msg.value = 0`, succeeds and lowers the caller's balance by the amount (to 0, an erased slot, when everything is withdrawn).
- `withdrawKeepsOtherSlots`: the same call leaves every other storage slot as it was. No assumption about keccak256 is needed.
- `withdrawKeepsOtherBalances`: the same call leaves every other user's balance as it was. This needs another user's slot to differ from the caller's, so the theorem takes `MappingSlotsInjective 1` as a hypothesis.
- `withdrawValueReverts`: `withdraw` is not payable.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts` (`Calldata.lean`): calldata shorter than 4 bytes, or with a selector that is none of the three functions, reverts (any caller, value and bytes).
- `dispatcherBalancesGetter` (`Getter.lean`): the getter `balances(a)` returns exactly the word at `mappingSlot 0 a`, so the slot the theorems call a balance is the one the contract reports. It leaves the storage as it was (`dispatcherBalancesGetterKeeps`) and reverts with a non-zero `msg.value` (`dispatcherBalancesGetterValueReverts`).
- Control `mutantWithdrawTooMuchWraps`: in the mutant without the balance check, withdrawing more than the balance succeeds and the balance wraps around. So `withdrawTooMuchReverts` depends on the check in the code.

`test/RatsolTest/Vault/Deposit.lean` does the same for `deposit`, which is payable and adds with checked arithmetic: `solc` emits `sum := add(balance, callvalue())`, then `if gt(balance, sum)` runs its panic block with code `0x11`. Storage, caller and `msg.value` are symbolic.

- `depositCredits`: when the balance plus `msg.value` fits in 256 bits, the call succeeds and the caller's balance becomes that sum.
- `depositOverflowReverts`: when it does not fit, the call reverts with the encoding of `Panic(0x11)` as revert data. The Foundry test checks the same revert data on the EVM.
- `depositPanicBranch`: the branch taken on overflow is `solc`'s panic block with code `0x11` (checked by the kernel on the code read from `solc`'s output).
- `depositKeepsOtherSlots` (no assumption about keccak256) and `depositKeepsOtherBalances` (with `MappingSlotsInjective 1`): a successful deposit changes nothing but the caller's balance.
- Control `mutantDepositOverflowWraps`: in `VaultUncheckedDeposit`, whose addition is `unchecked`, an overflowing deposit succeeds and the balance wraps around to the sum minus `2^256`. So `depositOverflowReverts` depends on the check in the code.

By symbolic execution (`test/RatsolTest/Vault/VC.lean`), `vault_meets` is `by vc_meets`, as for Owner: it rests neither on the theorems above nor on statements written out by hand. The invariant of `Vault.spec` is included: every call that does not revert keeps the balances adding up to what was deposited and not withdrawn, with the ghost variables as the function updates them. `vc_meets` uses `MappingSlotsInjective 1` from the statement, to tell another address's balance from the caller's, and to relate the sum of the balances after a write to the one before. Every theorem above that runs the code is proved by `vc_prove` alone; `withdrawTooMuchReverts`, `withdrawKeepsOtherBalances` and `depositKeepsOtherBalances` follow from them. On both mutants it fails, and the test checks the whole report: `withdraw(uint256)` does not revert for a withdrawal above the balance (`VaultBuggy`), and `deposit()` does not revert for a deposit that overflows the balance (`VaultUncheckedDeposit`).

Limits, stated plainly: the same as for Owner (fixed fuel, Yul read from a snapshot of one pinned `solc` version). The `withdraw` and `deposit` theorems take well-formed calldata (`calldataOf`): exactly the selector and one word for `withdraw`, exactly the selector for `deposit`; calldata with extra bytes is not covered. `msg.value` ranges over every word, although the total supply of ether keeps a real deposit far from overflowing.

## Tally: Yul functions and `leave`

`src/Tally.sol` in `ratsol-examples` keeps a count per address (`counts`, a mapping at slot 0) and a `total` (slot 1); `add(x)` adds `min(x, cap)` to both (`cap` at slot 2). It is the first example whose runtime code has Yul functions besides the dispatcher: Solidity's `_min` stays a function, `fun_min`, which returns early with `leave`, and both additions call `solc`'s `checked_add_uint256`. Symbolic execution runs such calls: it finds the function in the contract's function table, runs its body in a fresh variable scope, and reads its return variables.

`test/RatsolTest/Tally/Functions.lean` calls the two functions directly with symbolic arguments: `fun_min(a, b)` returns `min a b` (`funMin`; when `a < b` the `leave` ends the function with the value assigned before it), and `checked_add_uint256(a, b)` returns `a + b` when it fits (`checkedAddFits`) and reverts with `Panic(0x11)` otherwise (`checkedAddOverflowReverts`).

`test/RatsolTest/Tally/Add.lean` runs the whole dispatcher, with symbolic storage, caller and `x`:

- `addCredits`: when neither sum overflows, the caller's count and the total both grow by `min x cap`.
- `addKeepsOtherSlots` (no assumption about keccak256) and `addKeepsOtherCounts` (`MappingSlotsInjective 3`): nothing else changes.
- `addCountOverflowReverts`, `addTotalOverflowReverts`: if either sum would overflow, the call reverts with `Panic(0x11)`. `checkedAddPanicBranch`: the function that checks is `solc`'s checked addition with the panic block for code `0x11`.
- `addValueReverts`: `add` is not payable.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts` (`Calldata.lean`): calldata shorter than 4 bytes, or with a selector that is none of the four functions, reverts.
- `dispatcherCountsGetter`, `dispatcherTotalGetter`, `dispatcherCapGetter` (`Getters.lean`): each getter returns exactly the word in its slot (`counts(a)` the word at `countSlot a`), so the slots the theorems talk about are the ones the contract reports. `total()` and `cap()` write their result at the free memory pointer, read back with `mload(64)`. Each getter leaves the storage as it was and reverts with a non-zero `msg.value` (`dispatcherCountsGetterKeeps`, `dispatcherCountsGetterValueReverts`, ...).
- Control `mutantAddExceedsCap`: in the mutant, whose `_min` returns the larger value, an addition above the cap credits all of `x`. So the cap in `addCredits` comes from `fun_min` in the code.

The total is read after the count is written, so theorems that reach that read take `countSlot caller ≠ 1` as a hypothesis (it follows from `MappingSlotsInjective 3`, `countSlot_ne_total`).

By symbolic execution (`test/RatsolTest/Tally/VC.lean`), `tally_meets` is `by vc_meets`, the invariant of `Tally.spec` included: every call that does not revert keeps the counts adding up to `total`. The calls of `fun_min` and of the checked additions are executed like the rest of the code, and `vc_meets` splits the specification's `x < cap ? x : cap` into its two cases. The proof needs a higher `maxHeartbeats` (4000000) than the default. Every theorem above that runs the code, the direct calls of the two functions included, is proved by `vc_prove` alone; `addKeepsOtherCounts` follows from `addKeepsOtherSlots`. Those that run `add` past its value check (all but `addValueReverts`) also need `maxHeartbeats` 4000000. On `TallyBuggy` it fails on `add(uint256)`, on paths of both cases of `x < cap ? x : cap`: the call adds the larger of `x` and `cap`. Limits: as for Vault (fixed fuel, well-formed calldata, Yul from a snapshot of one pinned `solc` version).

## Token: `require` with a message, and checked subtraction

`src/Token.sol` in `ratsol-examples` is a minimal ERC-20-style token: `balanceOf` (a mapping at slot 0), `totalSupply` (slot 1), and `transfer(to, amount)`, which checks the caller's balance with `require(..., "insufficient balance")`, subtracts with checked arithmetic, adds to the receiver's balance, and returns `true`. `solc` checks `x - y` with `diff := sub(x, y)` and a panic if `gt(diff, x)`; `require` with a message writes the encoding of `Error(string)` from the free memory pointer and reverts with it.

`test/RatsolTest/Token/Transfer.lean` runs the whole dispatcher with symbolic storage, caller, receiver and amount. The balance of `a` is the word at `balSlot a` (`mappingSlot 0 a`).

- `transferMoves`: with enough balance, and when the receiver's new balance fits, the call returns `true` (its 32-byte encoding), the caller's balance drops by the amount and the receiver's grows by it. The receiver's balance is read after the caller's is written, so the theorem takes the two slots to differ; `transferMovesBetween` gets that from `MappingSlotsInjective 2` for two different addresses.
- `transferToSelfKeeps`: a transfer to oneself, with enough balance, returns `true` and leaves the balance as it was; `transferToSelfKeepsOtherSlots`: and every other slot.
- `transferKeepsOtherSlots` (no assumption about keccak256), `transferKeepsOtherBalances` and `transferKeepsTotalSupply` (`MappingSlotsInjective 2`): nothing else changes.
- `transferInsufficientReverts`: with less than the amount, the call reverts with the encoding of `Error("insufficient balance")` as revert data.
- `transferReceiverOverflowPanics`: when the receiver's balance would overflow, the call reverts with `Panic(0x11)`.
- `transferValueReverts`, `transferDirtyAddressReverts`: `transfer` is not payable, and an argument word with a bit set above bit 159 is not an address.
- `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts` (`Calldata.lean`), `dispatcherBalanceOfGetter` and `dispatcherTotalSupplyGetter` (`Getters.lean`): as for the other examples.
- Control `mutantSelfTransferMints`: in `TokenBuggy`, which reads both balances before writing either, a transfer to oneself adds the amount to the balance. So `transferToSelfKeeps` depends on the order of reads and writes in the code.

By symbolic execution (`test/RatsolTest/Token/VC.lean`), `token_meets` is `by vc_meets`, the invariant of `Token.spec` included: every call that does not revert keeps the balances adding up to `totalSupply`. The receiver's balance is read after the caller's is written; with `MappingSlotsInjective 2`, `vc_meets` turns the comparison of their slots into a comparison of the addresses and splits on whether the receiver is the caller. As for Tally, the proof needs `maxHeartbeats` 4000000. Every theorem above that runs the code is proved by `vc_prove` alone; `transferMovesBetween`, `transferKeepsOtherBalances` and `transferKeepsTotalSupply` follow from them. The five that run the whole transfer (`transferMoves`, `transferToSelfKeeps`, `transferKeepsOtherSlots`, `transferToSelfKeepsOtherSlots` and `mutantSelfTransferMints`) also need `maxHeartbeats` 4000000. On `TokenBuggy`, `vc_meets` fails on `transfer(address,uint256)`, on paths of a transfer to oneself, and `vc_prove` leaves goals open for `transferToSelfKeeps`'s statement about storage.

Revert data is part of a call's outcome because the fork's Yul `revert` keeps it since `ratsol-v0.5`; before, a reverted call's outcome was only `Revert`. Limits: as for Vault (fixed fuel, well-formed calldata, Yul from a snapshot of one pinned `solc` version). The constructor, which mints the supply to the deployer, is proved separately (see [Creation code and deployment](DEPLOYMENT.md)).

## Range: packed storage, `if/else` and `assert`

`src/Range.sol` in `ratsol-examples` keeps the smallest and the largest value included so far, `low` and `high`, two `uint128` packed in slot 0, and a `frozen` flag packed with the `keeper` address in slot 1. `include(x)` reverts with `Error("frozen")` if the flag is set, then takes an `if/else`: `x < low` writes `low`, otherwise `x > high` writes `high`; then `assert(low <= high)`. `setFrozen(f)` lets the keeper write the flag. `solc` writes a packed field by reading the slot, clearing the field with a mask and putting the shifted value in, so the other field of the slot is kept by the mask alone. The `if/else` becomes a Yul `switch` with `case 0` and `default`, and the `assert` an inline `Panic(0x01)` block.

`test/RatsolTest/Range/Fields.lean` names the four fields as `Ratsol.Layout.Field`s, and `fields_layout` proves they are the ones the layout rule gives Range's declarations. The theorems run the whole dispatcher with symbolic storage, caller and arguments; `word σ k` is the word in slot `k`.

- `includeBelow`, `includeAbove` (`Include.lean`): from a range with `low ≤ high` and `frozen` clear, `x < low` sets slot 0 to the old word with `low` set to `x`, and `x > high` to the old word with `high` set to `x`; `includeBelowKeepsOtherSlots` and `includeAboveKeepsOtherSlots`: no other slot changes. `includeInside`: for `low ≤ x ≤ high` the storage is unchanged.
- `includeBelowFields`, `includeAboveFields`: read back as fields, the written field holds `x` and the other field of the slot keeps its value. They follow from the theorems above and the packed field lemmas alone.
- `includeWidens`: from a range with `low ≤ high` and `frozen` clear, the call succeeds and the new range contains `x` and the old range, so `include` keeps `low ≤ high`.
- `includeBrokenRangePanics`: the `assert` fails only from storage that already breaks the invariant: for `high < x < low` the call reverts with `Panic(0x01)`. From a range with `low ≤ high`, the three theorems above show that it does not fail.
- `includeFrozenReverts`, `includeValueReverts`, `includeDirtyReverts`: a set `frozen` byte reverts with `Error("frozen")`; a value, or an argument word with a bit set above bit 127, reverts.
- `setFrozenByKeeper`, `setFrozenKeepsOtherSlots`, `setFrozenFields` (`SetFrozen.lean`): called by the keeper, `setFrozen(f)` sets the `frozen` byte to `f`, keeps `keeper` and every other slot. `setFrozenNotKeeperReverts`: anyone else reverts with `Error("not keeper")`. `setFrozenDirtyBoolReverts`, `setFrozenValueReverts`: an argument word other than 0 or 1, or a value, reverts.
- `dispatcherLowGetter`, `dispatcherHighGetter`, `dispatcherKeeperGetter`, `dispatcherFrozenGetter` (`Getters.lean`): each getter returns its field of the packed slot, leaves the storage as it was and reverts with a non-zero `msg.value` (`dispatcherLowGetterKeeps`, `dispatcherLowGetterValueReverts`, ...); `frozen()` returns 1 for any non-zero byte. `dispatcherShortCalldataReverts`, `dispatcherUnknownSelectorReverts` (`Calldata.lean`): as for the other examples.
- Control `mutantIncludeSetsHigh`, `mutantIncludeInsideShrinks`: `RangeBuggy`, whose `else` branch does not compare `x` with `high`, lowers `high` for `low ≤ x < high`. So `includeInside` depends on the nested `if`.

By symbolic execution (`test/RatsolTest/Range/VC.lean`), `range_meets` is `by vc_meets`. `vc_simp` turns the masks and shifts of the packed fields into arithmetic on the slot word, and the specification's fields are read the same way, the invariant included. The `if/else` of `include` is split into its three cases, and the `assert` after it is unreachable under the invariant `low <= high` before the call, which every call that does not revert keeps. `setFrozen`'s check that its argument is a clean `bool` is decided from `f < 2`. As for Tally and Token, the proof needs `maxHeartbeats` 4000000; the file builds in about 50 s, the failing run on the mutant included. On `RangeBuggy` it fails on `include(uint128)`, on the path where `x` is inside the range: the call sets `high` to `x`. Every theorem above that runs the code is proved by `vc_prove` alone, with the default `maxHeartbeats`; `includeBelowFields`, `includeAboveFields`, `includeWidens`, `setFrozenFields` and `mutantIncludeInsideShrinks` follow from them.

Limits: as for Vault (fixed fuel, well-formed calldata, Yul from a snapshot of one pinned `solc` version). The layout of the four fields comes from the layout rule, which `lake exe crossCheck` compares with `solc`'s `storageLayout` (see [READING-SOLC.md](READING-SOLC.md)), and the getter theorems tie it to what the contract reports. The constructor is proved in `Constructor.lean` (see [Creation code and deployment](DEPLOYMENT.md)).

## Listing: value types of several widths

`src/Listing.sol` in `ratsol-examples` is an offer by its `seller`. The `address` and a `uint96` price fill slot 0; a `uint64` expiry, a `uint8` count of extensions and a `bytes4` tag share slot 1; a `bytes32`, the hash of the terms, fills slot 2. `raise` adds to the price, `extend` writes two fields of slot 1 at once, `describe` writes the tag and the terms.

A `bytesN` has two places. In calldata, in return data and on the stack `solc` keeps it in the high bytes of the word, and in storage in the bytes of its field. RatSOL takes its value to be the number its bytes write, which is what the field holds; its word is that number times `2 ^ (256 - 8 * N)` (`SolType.encode`). The statement about a call quantifies over the values and passes their words, and the code's check that the rest of the word is 0 is decided from that form.

`test/RatsolTest/Listing/Spec.lean` writes out the statement of every function, and the kernel checks that they are the translation of `Listing.spec` (`listingSpec_translate`). `listing_meets` (`VC.lean`) is `by vc_meets`, with `maxHeartbeats` 4000000; the file builds in about four minutes, the failing runs on the mutants included. `Mutants.lean` proves that neither mutant meets the specification (`listingTruncatedPrice_fails`, `listingWrongTag_fails`).

Limits: as for Range. The constructor is run in a scenario, not proved.

## Position: signed integers

`src/Position.sol` in `ratsol-examples` keeps a profit or loss `pnl`, an `int256` in slot 0, and in slot 1 a `tick` and its limit `lower`, two `int24`, packed with the `keeper` address. `position_meets` (`test/RatsolTest/Position/VC.lean`) is `by vc_meets`: `settle(delta)` and `charge(fee)` add and subtract exactly, and revert exactly when the result is not an `int256`; `shift(by)` does the same on `int24`; `moveTick(to)` reverts exactly when `to` is below `lower`, compared as signed numbers; and each write to slot 1 keeps the other fields.

`solc` checks a signed sum by comparing it with an operand (`int256`) or with the ends of the type (`int24`), and rejects an `int24` argument that is not its own `signextend`. `vc_simp` turns these into statements on the integers the words stand for (`Ratsol/VC/Signed.lean`), the ones the specification is written with.

Control: `PositionBuggy`, whose `settle` skips the addition unless `delta > 0`, does not meet the specification: `vc_meets` proves the other functions and leaves `settle` open.

Products, quotients and remainders of signed numbers are proved for the Yul functions `solc` compiles them to (`Ratsol/Yul/CheckedSigned.lean`); `vc_meets` does not use these theorems yet. Mappings to `intN` and `intN` ghost variables are outside the subset.

## Events

A contract that emits events can be proved like any other. `log0` to `log4` append to a log that no opcode reads, so an event changes neither the storage, nor the returned bytes, nor when a call reverts. `vc_simp` runs it as a step that leaves the log as an opaque term (`Ratsol/VC/Event.lean`), and reads the log only at the end of a path, to compare it with the [`emits`](SPECIFICATIONS.md#events) clauses of the function (`Ratsol/VC/Emit.lean`). What does change is memory: `solc` writes the event's data past the first three words, and it is still there when the code after the event computes the slot of a mapping entry, reverts with data or returns a word. The lemmas of `Ratsol/Yul/Words.lean` hold whatever is there, in a function and in a constructor.

`test/RatsolTest/Events/Events.sol` emits an event with each of the five opcodes, with `indexed` arguments and with no data or one or two words of it, and its specification lists them all. `events_meets` (`VC.lean` there) is `by vc_meets`. Control: `EventsBuggy`, whose `transfer` emits the same events but overwrites the receiver's balance, does not meet the specification: `vc_meets` leaves `transfer` open, and the replay of a call confirms it.

`test/RatsolTest/Emits/Emits.sol` is about the clause itself: an event with a condition, arguments of types whose word is not the value (`int64`, `bytes4`, `bytes20`), an event without arguments, a condition on the returned value, and a function that emits nothing. `emits_meets` is `by vc_meets`. Control: `EmitsBuggy` has one mistake in each function (an event is missing, has a wrong argument, is emitted twice, is emitted when its condition does not hold, or is not in the specification). `vc_meets` proves none of the five, and the replay of a call confirms each.

## Allowances

`test/RatsolTest/Allowance/Allowance.sol` has `mapping(address => mapping(address => uint256)) allowance` next to `balances`, whose sum its specification keeps equal to `supply`. The specification reads `allowance[a][b]` with every kind of key: `approve` sets `allowance[msg.sender][spender]` and keeps every other one, `revokeForOwner` uses a key read from storage (`allowance[owner][spender]`), and `transferFrom` lowers `allowance[from][msg.sender]` and moves the balance. `allowance_meets` (`VC.lean` there) is `by vc_meets`. Control: `AllowanceBuggy`, whose `approve` swaps the two keys and whose `transferFrom` does not lower the allowance, does not meet the specification: the replay of a call confirms each bug.

## The zero address

`test/RatsolTest/ZeroAddress/ZeroAddress.sol` has `address(0)` where a token has it: `mint` and `approve` reject it, `mint` and `burn` emit it as the sender or the receiver, `renounce` stores it as the owner, and `zeroBalance` reads `balanceOf[address(0)]`. Its specification writes it in `reverts_if`, `ensures`, `emits` and an invariant, and as a key of `balanceOf` and `allowance`. `zeroAddress_meets` (`VC.lean` there) is `by vc_meets`, with the solver. Control: `ZeroAddressBuggy` has one mistake in each of these functions. `ratsol verify` disproves it, and its counterexamples for `mint` and `approve` have the zero address as the argument.

## ERC20: transfers, allowances and events together

`src/ERC20.sol` in `ratsol-examples` is an ERC-20 token with `transfer`, `approve`, `transferFrom` and the `Transfer` and `Approval` events. An allowance of `type(uint256).max` is unlimited: `transferFrom` does not lower it. `erc20_meets` (`test/RatsolTest/ERC20/VC.lean`) is `by vc_meets`: `approve` sets one allowance, `transfer` and `transferFrom` move the amount and revert exactly when they should, no other balance or allowance changes, and each emits exactly its one event. The specification has no invariant, so it says nothing about the constructor.

`transferFrom` branches on the allowance and on whether `from` is `to`, and writes both mappings, so its proof needs more heartbeats than those of the other examples: `erc20_meets` sets `maxHeartbeats` to 10000000, which is also the default limit of `ratsol verify`.

Control: `ERC20KeepsAllowance`, whose `transferFrom` does not lower the allowance, `ERC20UncheckedAllowance`, whose `transferFrom` does not check the allowance, so that lowering it wraps around, and `ERC20SilentTransferFrom`, whose `transferFrom` emits no `Transfer`, do not meet the specification: the replay of a call confirms each bug.

## Inheritance, modifiers, custom errors, several return values, structs, `receive` and `fallback`

Six small examples in `ratsol-examples`, each about one construct. Their specifications need `ratsol` 0.2.0, except that of Gate. `ratsol verify` proves each of them and disproves its mutant; there is no theorem about them in this repository.

| Example | Construct | Mutant that does not meet the specification |
|---|---|---|
| CappedCounter | A base contract and an interface, `override`, `super`, and an invariant over a variable of each contract, which the constructor establishes | CappedCounterBuggy (checks the cap before it adds) |
| Gate | Modifiers with a check before the body, and one with code after it | GateBuggy (a function lacks its modifier) |
| Budget | Custom errors, with `revert` and with `require` | BudgetBuggy (spends what is left, where it should revert) |
| Quote | Functions with two return values | QuoteBuggy (the second value is wrong at the limit) |
| Lending | Structs: in a mapping, in a state variable, as a parameter and as a return value | LendingBuggy (compares only the new amount with the deposit, not the whole debt) |
| Receiver | `receive` and a `fallback` that is not payable | ReceiverBuggy (`fallback` is payable) |

## Proof time: hand-written proofs and `vc_prove`

The theorems above were first proved by hand: each proof ran `yul_exec` with the lemmas its path needed and closed the goal with its own steps. They are now proved by `vc_prove`, with nothing written for each theorem. The table compares the files that hold them (`AccessCheck*.lean` and `Dispatcher.lean` for Owner; `Withdraw.lean`, `Deposit.lean`, `Getter.lean` and `Calldata.lean` for Vault; `Functions.lean`, `Add.lean`, `Getters.lean` and `Calldata.lean` for Tally; `Transfer.lean`, `Getters.lean` and `Calldata.lean` for Token; `Include.lean`, `SetFrozen.lean`, `Fields.lean`, `Getters.lean` and `Calldata.lean` for Range) at commit `4abbe8e`, before the symbolic execution tactics of `Ratsol/VC/` were added, when every proof was written by hand, and today. Each file was checked alone with `lake env lean`, one after the other, at the lowest priority (`nice -n 19`), on a 10-core machine shared with other work: the load average was 5.2 to 10.4 for the first run and 3.3 to 6.4 for the second, so the numbers are rough.

| Example | Time before | Time now | Lines before | Lines now |
|---|---|---|---|---|
| Owner | 10.9 s | 8.7 s | 471 | 307 |
| Vault | 9.5 s | 15.9 s | 496 | 344 |
| Tally | 20.1 s | 98.6 s | 636 | 373 |
| Token | 21.1 s | 87.7 s | 568 | 329 |
| Range | 15.2 s | 64.9 s | 947 | 562 |
| Total | 76.8 s | 275.8 s | 3118 | 1915 |

The proofs are shorter but slower to check. Most of the extra time is in three files, whose theorems follow `add`, `transfer` and `include` to their end: `Add.lean` (from 13.1 s to 90.6 s), `Transfer.lean` (17.0 s to 83.3 s) and `Include.lean` (5.1 s to 46.5 s). Where the time goes inside `vc_prove` has not been measured yet. A hand-written proof passed `yul_exec` only the lemmas its path needed and named the facts that close each goal, while `vc_prove` uses the same set of lemmas on every path and finds the closing facts itself, so it is expected to be slower.
