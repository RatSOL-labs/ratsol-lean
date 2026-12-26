# ratsol-lean

The trusted core of Ratsol, written in Lean 4.

Ratsol aims to give Solidity smart contracts, including contracts written by AI, a machine-checked proof that they meet their specification. It verifies the Yul IR that `solc` produces (via-IR pipeline), without a new programming language and without replacing `solc`.

> **Status:** public beta (0.x). This repository has no releases of its own: each release of [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli) is made for one commit of it, which `ratsol setup` installs, and the [release notes](https://github.com/RatSOL-labs/ratsol-cli/blob/main/CHANGELOG.md) cover both. To verify contracts, install `ratsol-cli`; to report a problem, open an issue [there](https://github.com/RatSOL-labs/ratsol-cli/issues/new/choose).

What works today: `lake exe ratsol-core`, which verifies a contract compiled by `solc` against its specification, or finds a counterexample, and writes the result as JSON (the Lean side of `ratsol verify` in [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli), see "Verifying a contract" below), the Yul semantics dependency, a Yul parser that reads `solc`'s output, a `yul_exec` tactic for symbolic execution, an axiom-policy checker, Solidity's storage layout rule and function selectors in Lean, cross-checked against `solc`'s output, and machine-checked proofs about the whole runtime dispatcher of six examples, Owner, Vault (a mapping, so storage slots computed with keccak256, and an addition checked for overflow), Tally (Yul functions, including an early return with `leave`), Token (an ERC-20-style `transfer`: `require` with a message, checked subtraction, revert data), Range (packed storage, `if/else` and `assert`) and Listing (`uint8`, `uint64`, `uint96`, `address`, `bytes4` and `bytes32` in three slots), with symbolic storage and caller, every theorem that runs the code proved by symbolic execution alone (`vc_prove`, see below), and a first version of the specification language: a specification of each of the eight examples, translated into Lean statements that are proved for the contract (by `vc_meets`, symbolic execution with no reasoning specific to the contract) and disproved for its mutants, by a theorem or, for Position's and ERC20's, by the replay of a call (see "Specifications"). Four of those specifications, Vault's, Tally's, Token's and Range's, have an invariant (Vault's over two ghost variables): `vc_meets` proves that every function keeps it, and a proof about each contract's creation code shows that the deployment establishes it (see "Creation code and deployment"). `ratsol-core` proves all eight, for the four with an invariant the deployment too, and, with `cvc5`, disproves each mutant with a counterexample.

## What lives here

Everything that decides *what is proved* lives in Lean, so that every `PROVED` result is a Lean theorem accepted by the Lean kernel.

| Path | Purpose |
|---|---|
| `Ratsol/Yul/` | Parser from `solc`'s Yul text to a Lean AST, and the bridge to the Yul/EVM semantics ([RatSOL-labs/EVMYulLean](https://github.com/RatSOL-labs/EVMYulLean), a pinned fork of Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean) taken from Apache-2.0 commit `047f630`, pinned at tag `ratsol-v0.6`: ported to Lean v4.37.1, with zero padding the Lean kernel can evaluate, the semantics fixes listed in `lakefile.lean`, the revert data of Yul `revert` kept in the outcome, and the bytes and data objects of the code being run, which creation code reads) |
| `Ratsol/Abi/` | ABI encoding for the supported subset (function selectors, static argument encoding), cross-checked against `solc` |
| `Ratsol/Math/` | Facts about numbers behind library functions such as `mulDiv`, `sqrt` and `log2` |
| `Ratsol/Layout/` | Solidity storage layout rules, cross-checked against `solc`'s storage layout, and per-compilation getter lemmas |
| `Ratsol/Solc/` | Reading `solc`'s standard JSON output, and the cross-check of Lean's layout and selectors against it |
| `Ratsol/Spec/` | Translation of the specification language into Lean theorem statements |
| `Ratsol/Verify/` | `ratsol-core`: from `solc`'s output and a specification to a theorem Lean checks, or to a counterexample, and the result as JSON |
| `Ratsol/Ghost/` | Ghost variables (functions of state, and per-transaction ghosts) and their lemma library |
| `Ratsol/VC/` | Verification condition generation and proof automation, including reconstruction of solver proofs |
| `Ratsol/Replay/` | Concrete replay of counterexamples on the executable semantics |
| `schema/` | The data contract between the Rust CLI (`ratsol-cli`) and this core: the inputs it accepts and the JSON schema of the result it returns (see `schema/README.md`) |
| `docs/` | [`TRUSTED-BASE.md`](docs/TRUSTED-BASE.md): what a result relies on without proof |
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
lake exe tokenScenarios     # runs the Token example's concrete scenarios
lake exe rangeScenarios     # runs the Range example's concrete scenarios
lake exe listingScenarios   # runs the Listing example's concrete scenarios
./difftest/run.sh           # differential test against the EVM (also needs Foundry and solc 0.8.39)
python3 scripts/check_yul.py ../ratsol-examples  # checks the Yul snapshots against solc (needs Foundry)
python3 scripts/check_solc_json.py ../ratsol-examples  # checks the solc JSON snapshots (needs Foundry and solc 0.8.39)
python3 scripts/check_openzeppelin_yul.py <openzeppelin-contracts>  # checks the mulDiv, sqrt and log2 snapshots (needs OpenZeppelin Contracts 5.7.0 and solc 0.8.39)
python3 scripts/check_test_yul.py     # checks the snapshots of the contracts kept here (needs solc 0.8.39)
python3 scripts/check_constructs.py   # checks what `ratsol verify` says about each Solidity construct (needs ratsol-cli, solc 0.8.39 and cvc5; about 40 minutes)
lake exe crossCheck         # compares Lean's storage layout and selectors with the solc JSON snapshots
lake exe specCheck          # checks each example's specification and prints its SHA-256
python3 scripts/check_specs.py ../ratsol-examples  # checks the specification snapshots and their hashes
lake exe counterexampleReplays  # replays a counterexample for each mutant (see "Counterexamples")
lake exe ratsol-core verify ...  # verifies a contract (see "Verifying a contract"; ratsol-cli runs it)
lake exe ratsol-core spec-new ...  # writes a skeleton specification (see "Starting a specification"; ratsol-cli runs it)
```

`lake build` fails if any proof stops checking or if a theorem marked with `#assert_proved` depends on an axiom outside the policy below.

The SMT solver that `vc_meets` can close open goals with (see "Closing open goals with an SMT solver") comes from [lean-smt](https://github.com/ufmg-smite/lean-smt) and [lean-cvc5](https://github.com/abdoo8080/lean-cvc5), pinned in `lake-manifest.json`. Building lean-cvc5 downloads a static build of cvc5 and links it into a library that Lake loads for the modules that use the solver; `lean` run by hand on such a file needs `--load-dynlib=.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.dylib` (`.so` on Linux). `smt` is required before `evmyul` in `lakefile.lean` so that the semantics' Mathlib version is the one used.

## Axiom policy

A result counts as `PROVED` only if the theorem depends on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. `sorryAx` and native evaluation (which trusts the Lean compiler) are rejected: `native_decide` and `bv_decide` record it as an auxiliary axiom added for each use (older Lean versions used `Lean.ofReduceBool`). `Ratsol/Axioms.lean` enforces this with `#assert_proved`, and `test/RatsolTest/AxiomPolicy.lean` checks that it really rejects `sorry`, `native_decide` and `bv_decide`. `#report_axioms` only reports a theorem's axioms, as JSON, for `ratsol-core`, which applies the same policy to the result of `lean --json`.

The axioms are only one part of what a result relies on. [`docs/TRUSTED-BASE.md`](docs/TRUSTED-BASE.md) lists all of it: the semantics, the parser, the kernel, keccak256, and `solc`'s step from Yul to bytecode.

## What exists today

| File | Content |
|---|---|
| `Ratsol/Axioms.lean` | `#assert_proved`: fails the build unless a theorem satisfies the axiom policy; `#report_axioms`: a theorem's axioms as JSON |
| `Ratsol/Yul/StepLemmas.lean` | One `rfl` lemma per supported opcode, unfolding EVMYulLean's `step` |
| `Ratsol/Yul/UInt256.lean` | `simp` lemmas that evaluate `UInt256` operations on literals (comparisons, shifts, bitwise including `xor` and `byte`, `add`, `sub`, `mul`, `div`, `mod`, `exp`, `addmod`, `mulmod`, signed less-than), and small facts about words (`ofNat_toNat`, `toNat_lt`, `exists_ofNat`) |
| `Ratsol/Yul/Signed.lean` | The same for the signed operations, which read a word in two's complement: `sgt`, `signextend`, `sar`, `sdiv` and `smod` |
| `Ratsol/Abi/Panic.lean` | `panicData code`, the ABI encoding of the error `Panic(uint256)` that `solc`'s checks revert with (code `0x11` for arithmetic, `0x01` for `assert`), and `panic_H_return`: after `solc`'s panic writes (`mstore(0, shl(224, 0x4e487b71))`, `mstore(4, code)`), `revert(0, 0x24)` returns exactly `panicData code`, whatever memory held before |
| `Ratsol/Abi/PanicLibrary.lean` | `panicLibrary_H_return`: OpenZeppelin's `Panic.panic(code)` writes its error differently from `solc` and reverts with the same `panicData code`; the code `0x12` for a division by zero |
| `Ratsol/Abi/Error.lean` | `errorData msg`, the ABI encoding of the error `Error(string)` that `require` with a message reverts with (messages of at most 32 bytes), and `error_H_return`: after `solc`'s four writes from the free memory pointer, `revert(memPtr, 100)` returns the selector, the offset, the length and the message, whatever memory held before |
| `Ratsol/Abi/Types.lean` | `SolType`, the Solidity types of the supported subset (`uintN`, `intN`, `bytesN`, `address`, `bool`, mappings with a value-type key), with the name `solc` prints for each, its size in storage, and the ABI word of a value (`encode`: a `bytesN` is at the high end of its word, and the sign of an `intN` fills the bits above it) |
| `Ratsol/Abi/Selector.lean` | A function's canonical signature (`signature`), the parameters of a public variable's getter (`getterParams`), and `selector`, the first 4 bytes of keccak256 of a signature, computed by native code |
| `Ratsol/Abi/Calldata.lean` | Static ABI calldata (`calldataOf`) and what a dispatcher reads from it for any arguments: `calldatasize`, `calldataload` of each argument (`calldataload(4)`, `calldataload(36)`, ...), and the selector of any calldata of at least 4 bytes, shifted down or masked in place as `msg.sig` reads it (`selector_mask_eq`) |
| `Ratsol/Yul/Storage.lean` | `Std.TransCmp` for the storage and account map comparators, so `simp` can read a slot back after `sstore` on symbolic storage; reading the same slot or any other slot after `sstore` of 0 (which erases the slot); `sstore` keeps the account's code, so Yul functions are still found after a write |
| `Ratsol/Yul/Memory.lean` | The return data of `mstore` followed by `return`: a word written to memory reads back as the same word. The bytes `keccak256(0, 64)` hashes after `mstore(0, k)` and `mstore(32, p)`, the way `solc` computes a mapping slot. The bytes of any memory after `mstore(p, v)` at any offset (`mstore_toList`). `mload(64)` reads back the free memory pointer every call sets first, also after slot computations (`lookupMemory_word2`). Several writes from one offset (`mstore_toList_split`). Memory after `mstore(64, 128)`, as every call starts (`free_pointer_memory`) |
| `Ratsol/Yul/Checked.lean` | Checked arithmetic: `solc`'s panic block as statements (`panicBlock`), and what running it does (`exec_panicStores`, `exec_panicBlock`) |
| `Ratsol/Math/MulDiv.lean`, `Ratsol/Yul/MulDiv.lean` | OpenZeppelin's `mulDiv`: the arithmetic behind it on natural numbers, and `call_mulDiv`, what a call of the function `solc` compiles it to does (see below) |
| `Ratsol/Yul/MulDivConstant.lean` | `call_mulDivConstant`, the same for the function `solc` specializes for a constant divisor; `HasMulDiv`, that a contract has a `mulDiv` in one of the proved forms, and which operands are constants |
| `Ratsol/Math/Sqrt.lean`, `Ratsol/Yul/Sqrt.lean` | OpenZeppelin's `sqrt`: why six Newton steps give `⌊√a⌋` for every word, on natural numbers, and `call_sqrt`, what a call of the function `solc` compiles it to does |
| `Ratsol/Math/Log2.lean` | OpenZeppelin's `log2`: why its comparisons and its table give `⌊log₂ a⌋` for every word, on natural numbers |
| `Ratsol/Math/Signed.lean`, `Ratsol/Yul/CheckedSigned.lean` | The integer a word stands for in two's complement, with what the signed operations do to it; and what a call of the functions `solc` compiles checked `x * y`, `x / y` (on `int256` and `int24`) and `x % y` (on `int256`) to does |
| `Ratsol/Layout/Mapping.lean` | `mappingSlot p k`, the slot of `m[k]` for a mapping at slot `p`, and `MappingSlotsInjective`, the collision freedom of keccak256 that proofs about mappings take as a hypothesis (see "Assumption: keccak256" below), and what it gives for address keys: different addresses have different slots (`addr_ne`), none of them a static slot (`ne_static`) |
| `Ratsol/Layout/NestedMapping.lean` | What proofs assume of the slot of one entry `m[a][b]` of a mapping inside a mapping: it is apart from the static slots and the entries of the mappings at static slots (`NestedSlotApart`), and from another such entry (`NestedSlotsDistinct`); `nestedSlots_satisfiable`: some function has these properties for any list of entries (see "Assumption: keccak256") |
| `Ratsol/Layout/Packed.lean` | Packed storage: `Field`, a state variable's slot, byte offset and size as `solc`'s `storageLayout` gives them; `bits` and `setBits`, which read and write a range of bits of a slot word; reading a field after writing it gives the value written (`get_set_self`), and writing a field leaves every field of the slot that does not overlap it (`get_set_of_disjoint`) |
| `Ratsol/Layout/Storage.lean` | `layout`: Solidity's rule placing state variables in storage (declaration order, packing, a slot of its own for each mapping), and its properties: no two variables share a byte (`layout_pairwise_disjoint`), each fits in its slot (`layout_fits`), no variable shares a mapping's slot (`layout_mapping_alone`) |
| `Ratsol/Ghost/Sum.lean` | `mappingSum w p`: the sum of `m[a]` over every address `a`, for the mapping at slot `p`, as a natural number (it does not wrap around), with storage read by `w`; it does not change if no entry does (`mappingSum_congr`), changes by as much as the one entry that changes (`mappingSum_update`), is at least each entry (`le_mappingSum`), and is the one non-zero entry when there is only one (`mappingSum_eq_single`) |
| `Ratsol/Ghost/Storage.lean` | What one `sstore` does to the sum of a mapping, under `MappingSlotsInjective n`: writing `v` to `m[x]` adds `v - m[x]` (as an integer, `mappingSum_updateStorage_entry`), and a write to another mapping's entry, to a static slot or to an entry `m[a][b]` known to be apart (`NestedSlotApart`) leaves it unchanged |
| `Ratsol/Solc/StandardJson.lean` | Reads a contract from `solc`'s standard JSON output: what the AST declares (state variables, functions, getters) and what `solc` computed (`storageLayout`, `methodIdentifiers`); anything outside the subset is an error. The types of the constructor's parameters are read too (`readConstructorParams`); one outside the subset is kept as the reason, without failing the contract |
| `Ratsol/Solc/Artifacts.lean` | Reads what verification needs besides the interface from a contract's entry in the same output: `irOptimized`, the creation and runtime bytecode, and the compiler version and settings `solc` records in the metadata; `keccak256Hex` for the bytecode hashes |
| `Ratsol/Solc/Bytecode.lean` | `solc_bytecode%`: a contract's creation or runtime bytecode from `solc`'s standard JSON output, read while elaborating and produced as a `ByteArray` literal the kernel can compute with |
| `Ratsol/Solc/Constructs.lean`, `Ratsol/Solc/Location.lean` | `constructs`: the constructs in the code of a contract that can run, from the AST, with the Yul each becomes, for the reasons of `ratsol-core`; `Sources.at`: the file and line of an AST node |
| `Ratsol/Solc/CrossCheck.lean` | `check`: Lean's layout and selectors, computed from the declarations, against `solc`'s; `checkExpected`: a development's hand-written variables and selector constants against the same output |
| `Ratsol/Yul/Exec.lean` | `yul_exec` and `yul_exec [extra lemmas]`: one `simp` call that unfolds the interpreter and state operations, calls of Yul functions included; `yul_exec_core (config := …) (disch := …) [extra lemmas]`, `yul_exec` with another `simp` configuration and discharger |
| `Ratsol/Yul/Cst.lean`, `Lexer.lean`, `Parser.lean` | The Yul parser: `solc`'s Yul text (code blocks and the `object` notation) to a syntax tree that keeps everything the text says (see "Reading `solc`'s Yul" below) |
| `Ratsol/Yul/Print.lean`, `RoundTrip.lean` | The tree printed back as Yul; `readBlock` and `readObject` parse and check that the tree prints back as the text |
| `Ratsol/Yul/Lower.lean` | From the tree to EVMYulLean's AST; `readRuntime` goes from `irOptimized` text to the runtime `YulContract`, `readCreation` to the creation code |
| `Ratsol/Yul/Elab.lean` | `yul_runtime%` and `yul_creation%`: define the runtime contract or the creation code from `solc`'s output while elaborating |
| `Ratsol/Yul/Deploy.lean` | Running creation code as a deployment: `deployStateWith` (the creation bytecode and constructor arguments as the code's bytes, the data objects, empty storage), `creationObjects` (where `datasize` and `dataoffset` point, taken from the creation and runtime bytecode `solc` assembled; the runtime bytecode must be the end of the creation bytecode), `solcObjects_eq` and `creationObjects_eq` (the same objects from parts the kernel checks one by one, which takes far less memory), `abiWords` (the ABI encoding of the constructor arguments), and `deployedCode` |
| `Ratsol/Yul/ConstructorArgs.lean` | The ABI-encoded constructor arguments after the creation bytecode, for any bytecode and any number of arguments: the size of the code, memory after `codecopy` of the arguments, and word `i` of them |
| `Ratsol/Yul/CodeCopy.lean` | Memory lemmas for creation code: bytes copied from the code past the end of memory (`write_slice_past_end`) are the part of the creation bytecode or of the arguments they come from, reads inside or after a prefix of memory read the prefix or the rest, and `mstore` into memory split into words |
| `Ratsol/Yul/Words.lean` | Memory that starts with three words, whatever follows them (constructor arguments, the data of an event): the slot of a mapping entry computed in the first two, and a word written past the three and read back |
| `Ratsol/Yul/WordAt.lean` | The byte at any address after any write or copy (`byteAt_write`), and the word `mload` reads there (`wordAt`): `v` after `mstore(q, v)` at the same address, the word before at one a multiple of 32 away (`wordAt_write_word`), and unchanged by a write or a copy that does not reach it (`wordAt_write_of_disjoint`) |
| `Ratsol/Yul/DeployExec.lean` | `deploy_exec [extra lemmas]`: `yul_exec` that also unfolds `datasize`, `dataoffset` and the copies from the code's bytes |
| `Ratsol/Tactic/KernelRfl.lean` | `kernel_rfl`: an equality checked by the kernel alone, for claims such as "the parser reads this text as this contract" |
| `Ratsol/VC/Omega.lean` | `vc_omega`: `omega` with the bounds of the words (`< 2^256`), addresses (`< 2^160`), storage slots and other `Fin n` values in the goal and the hypotheses, with a normal form and simple bounds for products, quotients and remainders of variables, with the squares around a root `Nat.sqrt a`, with the powers of two around a logarithm `Nat.log2 a`, and with the value of a signed number (`signedValue`, `signExtend`) in each case of its sign; also as the discharger of a `simp` rewrite; `proveByOmega?` for simprocs. A building block of `vc_meets` |
| `Ratsol/VC/Bitwise.lean` | `andMask` and `orSep`, simprocs that turn `solc`'s packed-storage masks into arithmetic `omega` reads: `x &&& mask` (mask on either side) for a run of ones, a hole or several runs of whole bytes as `/`, `%`, `*`, `+`, and `a ||| b` as `a + b` when their bits are apart, for a field with a constant value too. They run only when named in `simp only [...]` |
| `Ratsol/VC/Fields.lean` | `readDiv` and `readMod`, simprocs that read a field with `/ 2 ^ p` and `% 2 ^ p` from the sum of fields a word was written as, where `omega` does not always find a proof; `castDiv` and `castMod` do the same for a specification's integers |
| `Ratsol/VC/Code.lean` | `add_code_eqns`: the equations `c.dispatcher = …` and `c.functions = …` for each contract constant in the goal, as hypotheses, so `simp` reads the code where the interpreter needs it and the contract stays folded elsewhere; `clear_code_eqns` |
| `Ratsol/VC/Library.lean` | Calls of library functions with a proved definition: `provedByTable`, by which the kernel checks that a contract's function table holds the definition, and `rewriteCall`, which replaces a call by its result |
| `Ratsol/VC/MulDiv.lean`, `Ratsol/VC/Sqrt.lean` | `mulDivFacts` and `sqrtFacts`: which functions of a contract have the definition of `mulDiv` or `sqrt` that is proved; `mulDivCall` and `sqrtCall`, the simprocs of `vc_simp` that replace a call of one by its result |
| `Ratsol/VC/Division.lean` | `truncDiv` and `truncMod`, simprocs that write a specification's `/` and `%`, which round toward zero, with Lean's: unchanged for a dividend that cannot be negative, by its sign otherwise |
| `Ratsol/VC/Log2.lean` | The rewrites of `vc_simp` that turn the words OpenZeppelin's `log2` computes into the logarithm, whether `solc` keeps the function or writes it into the caller |
| `Ratsol/VC/Event.lean` | `log0` to `log4` for `vc_simp`: an event appends to a log that no opcode reads, so only the active words of memory are followed (`logOp_eq`) |
| `Ratsol/VC/Switch.lean` | A `switch` as one `if` per case (`exec_switch`), used for a `switch` on a variable (`exec_switch_var`), so that a proof splits on a value it does not know, such as the base in `solc`'s power function |
| `Ratsol/VC/Step.lean` | `vc_simp`: one step of symbolic execution (`yul_exec` with the mapping lemmas) that stops at an `if` on the execution whose condition it cannot decide (`stopIte`, `pushMatch`), with storage reads as `slotWord`, masks as arithmetic, `solc`'s address cleaning (`% 2^160`) dropped when the value is an address, a word returned at `128` or at the free memory pointer as the word itself, the revert data of `solc`'s `Panic` and `Error` as bytes, an address read from a slot (`AccountAddress.ofUInt256`) as the word's low 160 bits, `solc`'s check that a `bool` argument is clean as a condition on the argument (`eq_ite`), and its overflow check of a product as whether the product fits in a word (`checked_mul`). It keeps a proof step for every rewrite by an `rfl` lemma (`implicitDefEqProofs := false`) and reduces a `match` by the matcher's equations rather than by evaluation (`matchEqn`, with `iota` off): without these, the kernel check of the proof can run out of memory (see the module docstring) |
| `Ratsol/VC/Signed.lean` | What `vc_simp` makes of signed code: `signextend`, `slt` and `sgt` as terms on the integers the words stand for (`signedValue`), sums and differences of `intN` narrower than a word, and the flags of `solc`'s overflow checks as one condition |
| `Ratsol/VC/Memory.lean` | The memory lemmas `vc_simp` uses: memory as three words after the free memory pointer and a slot computation, followed by whatever is written past them, `mload(64)` read from them, and the return of a word written past them; `mload` at any other address as `wordAt` (`lookupAt_eq_wordAt`); what `mcopy` and `calldatacopy` do to memory; `vc_mem_disch` and, for an address that is not a literal, `vc_mem_omega`, which compute the active words for their side conditions |
| `Ratsol/VC/Revert.lean` | The revert data of `solc`'s `Panic(code)` and `Error("message")` (`panic_H_return`, `error_H_return`) restated for `vc_simp`, with each offset and the shifted selector as a variable and an equation as a side condition, since `vc_simp` has made them literals by then |
| `Ratsol/VC/Mapping.lean` | Mapping slots under `MappingSlotsInjective n`: a comparison of two mapping slots is a comparison of the keys (`slot_eq_slot`), and a mapping slot is no static slot (`slot_eq_static`); the same for an entry `m[a][b]` the statement assumes something of (`nested_eq_slot`, `nested_eq_static`, `nested_eq_nested`); `vc_mapping_simp` rewrites with them, for keys that fit in an address |
| `Ratsol/VC/Sum.lean` | `vc_sum_facts`: for each sum over a mapping in a goal, over the storage after the call's writes, the facts of `Ratsol/Ghost/Storage.lean` for each write down to the storage before the call, with each sum then a variable, so that `vc_omega` relates the sums after the call to the sums before it; a write to a slot the lemmas do not cover gives no fact |
| `Ratsol/VC/Loop.lean` | `vc_loop`: `vc_simp` with the hypotheses (and the mapping lemmas, when the context has a collision freedom hypothesis), a case split at each `if` the context does not decide, and `vc_leaf` at the end of each path: arithmetic by `vc_omega`, with packed fields read from the word they were written to (`Fields.lean`), addresses compared by their numbers and a returned word as the witness of a statement's `∃ res` (with or without an `ensures`), the mapping lemmas, and a case split on each `if` in the hypotheses (a specification's `c ? a : b`, or `solc`'s check that a `bool` argument is clean), where a case that compares two different word literals is closed, and the facts about the sums over a mapping (`vc_sum_facts`); `decide` on a goal with no variable left, such as revert data compared with the bytes a statement expects (`vc_decide`), unless it is about the sum of a mapping; what it cannot close stays open |
| `Ratsol/VC/Meets.lean` | `meets_goals`: `Meets interface code text` as one goal per specified function, tagged with its signature, with the statement unfolded (the specification is evaluated by the compiled code and the result checked by the kernel). `vc_meets`: those goals proved by `vc_loop`, with nothing specific to the contract; if goals are left open it fails with a report that names each function, the half of its statement that is not proved and the open path through the code, or the error its proof stopped with (out of heartbeats, the functions not tried). With the option `ratsol.vc.jsonReport` it also logs the result of each function as a JSON object, with an SMT query for each open goal. `establishes_goal`: `Establishes interface params deploy text` as one goal, the specification's statement about a deployment (`Checked.initStatement`) unfolded, with the specification checked the same way; the proof, about the contract's creation code, is left to the caller |
| `Ratsol/VC/Smt.lean` | `Smt.query`: an open goal as an SMT-LIB query on integers, whose models are candidate counterexamples (see [Counterexamples](#counterexamples)); `smt_query` logs it, for tests |
| `Ratsol/VC/Unfold.lean` | `@[vc_unfold]`, the attribute an example puts on the definitions its statements are written in (a slot, a balance read from storage, a selector, a packed field), once where each is defined |
| `Ratsol/VC/Prove.lean` | `vc_prove`: a theorem about a call written by hand, proved by symbolic execution with nothing written for the theorem. It introduces the statement's binders, turns word variables into numbers with their bound, splits on `Bool` variables, unfolds the outcomes of a call, the call itself, packed fields and the `@[vc_unfold]` definitions, reads storage as `slotWord`, adds `b ≠ a` for each hypothesis `a ≠ b` and the selector of calldata of at least 4 bytes, adds the code equations and runs `vc_loop` |
| `Ratsol/VC/ConstructorArgs.lean` | `argFacts`: what `vc_loop` needs to follow a constructor's arguments from the code's bytes to `mload`, as equations; `mload` of an argument after the arguments are copied |
| `Ratsol/VC/Deployment.lean` | `vc_deployment`: `DeploymentEstablishes interface params yul creation runtime text`, proved with nothing written for the contract. It reads the creation code and the data objects from `solc`'s output, each checked by the kernel, and runs the creation code with `vc_loop` from the empty storage, for any caller, value and constructor arguments; if goals are left open it fails with them, by part of the statement (see "Creation code and deployment") |
| `test/RatsolTest/VC/` | Tests of `vc_omega`, of the rounding of a specification's `/` and `%`, and of the simprocs on every mask the Range example uses and on reads of packed fields; of `vc_loop` on small goals (split, decided condition, other goals kept, a false goal left open, a returned word or bool, a returned word with no `ensures`, an `if` in a hypothesis, a no-overflow branch condition, `solc`'s check that a `bool` argument is clean, its overflow check of a product, addresses compared by their numbers, returned words by their values, `stop`), and `leaves_goal`, which checks that a proof ends without error and leaves a goal open; of the mapping lemmas and `vc_mapping_simp`; of `vc_simp` on the three ways the examples return a word on `solc`'s `Panic` and `Error` reverts, and on memory with several words, copies included; of a `switch` on an unknown value; of the steps of `vc_prove` that prepare a theorem (the selector of symbolic calldata, a packed field write as arithmetic); of `meets_goals` (the goals on Owner, a specification that does not check, a goal that is not `Meets`), of `establishes_goal` (the goal for a specification with a mapping, a ghost variable and a constructor parameter, without an invariant, with an invariant on a state variable, a specification that does not check, a goal that is not `Establishes`), of `vc_deployment` (small creation codes and Owner's, an invariant that is false after the deployment, creation code that does not end, constructor arguments, entries of a mapping written from them, several fields of one slot written from them and from constants, a parameter that is not a value, output that cannot be read, its JSON report, and the same results with the solver imported, `DeploymentSolver.lean`) and of `vc_meets`'s report when a proof runs out of heartbeats; of the SMT query of an open goal (the call's values and their bounds, mapping slots, a witness, a returned word, with or without an `ensures` or against a literal, a packed field); of `vc_meets` on invariants that a function does not keep, and on a function that writes several packed fields of two slots; of `vc_solver` (`Solver.lean`, see "Closing open goals with an SMT solver") |
| `test/RatsolTest/Ghost/` | Tests of the sums over a mapping: a transfer between two different addresses, written as two `sstore`s, leaves the sum unchanged; writes to a static slot and to another mapping do not touch it |
| `Ratsol/Spec/Sha256.lean` | SHA-256 in Lean, for the hash that names a specification; tested on the FIPS 180-4 vectors |
| `Ratsol/Spec/Syntax.lean`, `Lexer.lean`, `Parser.lean` | The specification language: its syntax tree, and the parser from `.spec` text to it, with line and column in errors |
| `Ratsol/Spec/Skeleton.lean` | `skeleton`: a first specification for a contract, with a comment in place of each function's clauses |
| `Ratsol/Spec/Term.lean` | What an expression means: a number (`Term`) or a proposition (`Formula`) about the storage before and after a call, the caller, `msg.value`, the arguments and the result |
| `Ratsol/Spec/Nested.lean` | The entries `m[a][b]` a specification names, and what a statement assumes of their slots |
| `Ratsol/Spec/Resolve.lean` | Names and types: state variables through the layout rule, functions through their selectors; anything outside the language is an error |
| `Ratsol/Spec/Statement.lean` | `translate`: one theorem statement per specified function; `Meets` (irreducible: proofs unfold it explicitly); `specHash` |
| `Ratsol/Spec/Verified.lean` | `Verified interface yul spec`: the runtime code the parser reads from the Yul text meets the specification text, the statement `ratsol-core` proves |
| `Ratsol/Replay/Sum.lean` | `sumOver?`: `sum(m)` on a concrete storage whose slots are static slots or entries of a mapping for known addresses, the sum of those entries; `sumOver?_sound`: that is the sum over every address, under `MappingSlotsInjective n` and what it assumes of entries of mappings inside mappings |
| `Ratsol/Replay/Eval.lean` | `Term.value?` and `Formula.truth?`: a specification expression computed on one concrete call, with `sum(m)` computed by `sumOver?`, `forall` decided by candidate values (exactly over at most 256 values) and unknown truths spread as in three-valued logic; proved to agree with `Term.eval` and `Formula.holds`, under `MappingSlotsInjective n` |
| `Ratsol/Replay/Replay.lean` | `Counterexample` (a caller, a value, arguments and the storage words, by slot or mapping entry) and `replay`: runs the call as a function's statement does and judges it against the specification; `replay_violated`: a `violated` verdict refutes the statement, under the specification's keccak256 hypothesis |
| `Ratsol/Verify/Result.lean` | The result of a verification (status, reason, contract, compiler, hashes, theorem and axioms, each function and its counterexample, the deployment, what is trusted) and its JSON form |
| `Ratsol/Verify/Input.lean` | `prepare`: checks `solc`'s output and the specification and stops with `ERROR` or `UNSUPPORTED`, or returns the Yul, the interface, the types of the constructor's parameters and the hashes |
| `Ratsol/Verify/Environment.lean` | `checkCode`: the Yul `ratsol-core` refuses: builtins the model has only a default for, or no other account for them to act on, loops and recursion (see "Verifying a contract") |
| `Ratsol/Verify/Skeleton.lean`, `Ratsol/Solc/Headers.lean` | `skeletonOf`: the skeleton for a contract of `solc`'s output, checked against its interface; `readHeaders`: the parameters' names and the return types it shows, from the AST |
| `Ratsol/Verify/Source.lean` | The Lean file that states and proves `Verified` for the contract and, for a specification with an invariant, `DeploymentEstablishes` |
| `Ratsol/Verify/Run.lean` | `verify`: runs `lean --json` on that file, with cvc5's library loaded for the solver, and turns its messages into a status (with the solver's reason for each goal left open), replays a proof through the kernel with `leanchecker` before it is `PROVED`, then looks for counterexamples if the proof leaves goals open |
| `Ratsol/VC/Solver.lean` | `vc_solver`: closes a goal with cvc5 through lean-smt, whose proof is rebuilt in Lean and checked by the kernel at once, or fails with the reason; `vc_meets` runs it on the goals it leaves open with `ratsol.vc.solver` (see "Closing open goals with an SMT solver") |
| `Ratsol/Verify/Model.lean` | `answer`: the values of a model in what `cvc5` prints; `counterexample`: the call they describe, from the constants a query names, with the ghost variables' values and, for a sum larger than the entries the model gives, entries for unused addresses that make up the rest |
| `Ratsol/Verify/Disprove.lean` | `disprove`: gives the query of each open goal to `cvc5`, replays the call of each model, and reports the first the replay confirms |
| `Ratsol/Verify/Main.lean` | `lake exe ratsol-core` |
| `Ratsol/Spec/Lemmas.lean` | Lemmas that turn the theorems about a dispatcher (revert data, slots after a call) into the form of a translated statement; a slot word after `sstore` (`slotWord_updateStorage`); `Meets` and `Establishes` from the checked specification (`meets_of_checkText`, `establishes_of_checkText`) |
| `Ratsol/Spec/Deployment.lean` | `deployment`: any contract's deployment, from `solc`'s Yul text and its creation and runtime bytecode; `DeploymentEstablishes`: every such deployment ends normally or reverts, and one that ends normally establishes the specification's invariant (see "Creation code and deployment") |
| `Ratsol/Yul/Harness.lean` | `txStateWith`: the state for one call to a contract at `contractAddr`, with any storage, caller, value and calldata; `callReverted`, `revertData`, `returnData`, `storageAfter` and `slotAfter` read the outcome. A call that ends in `invalid` counts as reverted, with empty revert data |
| `test/RatsolTest/*/Interface.lean` | Each example's state variables, the layout the kernel computes from them (the slots its proofs use), and the selector constants its proofs use |
| `test/RatsolTest/Solc/` | Tests of the JSON reader (the interface, and the Yul, bytecode and metadata) and of the storage comparison, and `lake exe crossCheck` (`Main.lean`) |
| `test/RatsolTest/Abi/`, `test/RatsolTest/Layout/` | Tests of type names, signatures and the layout rule, checked by the kernel |
| `test/RatsolTest/Addresses.lean` | `alice`, `bob` and `carol`, the addresses in the concrete scenarios (the same addresses as the Foundry tests) |
| `test/RatsolTest/Outcome.lean` | How the concrete scenarios print a revert: with its revert data, as the Foundry tests check it |
| `test/RatsolTest/Deployment.lean` | How the concrete scenarios deploy an example: its creation code runs on the creation bytecode from the `solc` output snapshot, followed by the constructor arguments, and must return exactly the snapshot's runtime bytecode; the calls after it run on the storage the constructor left |
| `test/RatsolTest/Semantics/Deploy.lean` | Tests of the data objects a deployment gets from the creation and runtime bytecode |
| `test/RatsolTest/*/Constructor.lean` | What the deployments of Owner, Tally, Token, Range and Vault do, for any caller and any constructor argument: the deployed code and the storage they leave, and for Tally, Token, Vault and Range that the deployment establishes the invariant of their specifications (see "Creation code and deployment") |
| `test/RatsolTest/Semantics/Invalid.lean` | A call that ends in `invalid` reverts with empty revert data, for every storage, caller and value; one that runs out of fuel does not |
| `test/RatsolTest/Semantics/Switch.lean` | Regression proofs for the `switch` fix |
| `test/RatsolTest/Semantics/Jumps.lean` | Regression proofs: a block stops after `break`, `continue` and `leave`, and a `switch` without `default` that matches nothing falls through |
| `test/RatsolTest/Semantics/Arithmetic.lean` | `mul`, `div`, `mod`, `exp`, `addmod`, `mulmod`, `xor` and `byte` on literals, run by `yul_exec`: overflow, division and modulo by zero, and `addmod`/`mulmod` past `2 ^ 256` |
| `test/RatsolTest/Semantics/Signed.lean` | `sgt`, `signextend`, `sar`, `sdiv` and `smod` on literals, run by `yul_exec`: negative operands, rounding, division by zero and `-2 ^ 255 / -1`; and `solc`'s check that an `int24` argument is clean, on a symbolic word |
| `test/RatsolTest/Owner/Code.lean` | Owner's runtime Yul (and a mutant without the access check) and its creation code, read from snapshots of `solc`'s output (`Owner.yul`, `OwnerBuggy.yul`), and a concrete version of the transaction harness |
| `test/RatsolTest/Owner/Scenarios.lean` | Nine concrete scenarios (two of them deploy the contract), the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Owner/AccessCheck.lean`, `AccessCheckAny.lean` | Proofs about the access-check fragment alone |
| `test/RatsolTest/Owner/Dispatcher.lean` | Proofs about the whole runtime dispatcher (see below) |
| `test/RatsolTest/Owner/VC.lean` | `owner_meets` by `vc_meets`, `owner_verified` (the Yul text meets the specification), `owner_meets_without_ensures` (the specification without its `ensures`), both statements of `Spec.lean` proved by `vc_prove`, and the report on the mutant, also as JSON (see below) |
| `test/RatsolTest/Receiver/Code.lean`, `Scenarios.lean` | Runtime Yul of the Receiver example (`receive` and `fallback`) and its mutant, and eight concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Vault/Code.lean`, `Scenarios.lean` | Runtime Yul of the Vault example and its two mutants, its creation code, and ten concrete scenarios, the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Vault/Withdraw.lean`, `Deposit.lean`, `Getter.lean`, `Calldata.lean` | Proofs about Vault's whole runtime dispatcher (see below) |
| `test/RatsolTest/Vault/VC.lean`, `Tally/VC.lean`, `Token/VC.lean`, `Range/VC.lean`, `Position/VC.lean` | `vault_meets`, `tally_meets`, `token_meets`, `range_meets` and `position_meets` by `vc_meets`, and the reports on the mutants (see below) |
| `test/RatsolTest/Tally/Code.lean`, `Scenarios.lean` | Runtime Yul of the Tally example (with Yul functions) and its mutant, its creation code, and twelve concrete scenarios (three of them deploy the contract), the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Tally/Functions.lean`, `Add.lean`, `Calldata.lean`, `Getters.lean` | Proofs about Tally's Yul functions, called directly, and about its whole runtime dispatcher (see below) |
| `test/RatsolTest/Token/Code.lean`, `Scenarios.lean` | Runtime Yul of the Token example and its mutant, its creation code, and twelve concrete scenarios (two of them deploy the contract), the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Token/Transfer.lean`, `Getters.lean`, `Calldata.lean` | Proofs about Token's whole runtime dispatcher (see below) |
| `test/RatsolTest/Range/Code.lean`, `Scenarios.lean` | Runtime Yul of the Range example (packed storage) and its mutant, its creation code, and thirteen concrete scenarios (one of them deploys the contract), the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Position/Code.lean`, `Interface.lean` | Runtime Yul of the Position example (an `int256`, and two `int24` packed with an address) and its mutant, with its state variables and selectors |
| `test/RatsolTest/ERC20/` | Runtime Yul of the ERC20 example (balances, allowances and events) and its two mutants, with their state variables and selectors, and `erc20_meets`, proved by `vc_meets` (see "ERC20") |
| `test/RatsolTest/Range/Fields.lean` | Range's four packed fields, proved equal to what `layout` gives its declarations (`fields_layout`), and `word`, a slot's word as a number |
| `test/RatsolTest/Range/Include.lean`, `SetFrozen.lean`, `Getters.lean`, `Calldata.lean` | Proofs about Range's whole runtime dispatcher (see below) |
| `test/RatsolTest/Listing/Code.lean`, `Scenarios.lean` | Runtime Yul of the Listing example (state variables of several widths) and its two mutants, its creation code, and sixteen concrete scenarios (one of them deploys the contract), the same as the Foundry tests in `ratsol-examples` |
| `test/RatsolTest/Listing/Spec.lean`, `VC.lean`, `Mutants.lean` | The statements `Listing.spec` translates to, written out; `listing_meets` by `vc_meets`; neither mutant meets the specification (see below) |
| `test/RatsolTest/MulDiv/Code.lean` | The contracts that use `mulDiv` (their sources and snapshots are next to it), what a call does in two of them, and the interpreter's result of a division by a constant |
| `test/RatsolTest/MulDiv/VC.lean` | Contracts that call `mulDiv`, rounded down, rounded up, with storage around the call and with constant factors and divisors, proved by `vc_meets` against specifications that say `x * y / d`; a specification that rounds the other way or divides by another constant is not proved |
| `test/RatsolTest/Sqrt/Code.lean` | The contracts that use `sqrt` (their sources and snapshots are next to it), the kernel's check that they hold the definition `call_sqrt` covers, and the interpreter's result on squares, their neighbours and the largest word |
| `test/RatsolTest/Sqrt/VC.lean` | Contracts that call `sqrt`, rounded down, rounded up and on a checked product with storage around the call, proved by `vc_meets` against specifications that give the squares around the result; specifications that are off are not proved |
| `test/RatsolTest/Log2/Code.lean` | The contracts that use `log2` (their sources and snapshots are next to it), and the interpreter's result at every power of two and its neighbours |
| `test/RatsolTest/Log2/VC.lean` | Contracts that use `log2`, rounded down, rounded up and stored after a checked sum, proved by `vc_meets` against specifications that give the powers of two around the result; specifications that are off are not proved |
| `test/RatsolTest/SignedOps/Code.lean` | A contract with signed products, quotients and remainders (its source and snapshot are next to it), whose function table the kernel compares with the definitions the theorems are about |
| `test/RatsolTest/*/Spec.lean` | Each example's specification (a snapshot, `<Example>.spec`), its translation checked by the kernel against statements written out in the file, and the proof that each mutant does not meet it (the proof that the contract does is in `VC.lean`) (see "Specifications") |
| `test/RatsolTest/Spec/` | Tests of the specification language, from SHA-256 to translation, and `lake exe specCheck` (`Main.lean`); `deployment` run on three examples' snapshots, and `DeploymentEstablishes` proved or refuted for small creation codes |
| `test/RatsolTest/Verify/` | Tests of `ratsol-core`'s steps: the JSON of a result, the stops of `prepare` before hashing, what `checkCode` refuses, the interface as printed in the generated file, and the status from Lean's messages; the reading of a solver's answer into a call, and the counterexample a confirmed call becomes |
| `test/RatsolTest/Events/` | `Events.sol`, a contract that emits an event with each of `log0` to `log4`, its mutant, their snapshots and specification, and `events_meets`, proved by `vc_meets` (see "Events") |
| `test/RatsolTest/Allowance/` | `Allowance.sol`, a contract with a mapping inside a mapping next to a mapping with an invariant over its sum, its mutant, their snapshots and specification, and `allowance_meets`, proved by `vc_meets` (see "Allowances") |
| `test/RatsolTest/Replay/` | Tests of the evaluation of a specification and of `replay`, and `lake exe counterexampleReplays` (`Main.lean`): a counterexample for each mutant |
| `test/RatsolTest/Diff/` | The EVMYulLean side of the differential test: Yul programs with their source text (`<yul ... >`), and `lake exe yulDiff` |
| `difftest/` | The EVM side of the differential test (see below) |
| `test/RatsolTest/Parser/` | Tests of each stage of the parser, and the check that it agrees with EVMYulLean's notation on the 49 differential test programs |
| `scripts/check_yul.py` | Checks that the examples' snapshots of `solc`'s output (`test/RatsolTest/*/*.yul`, except `MulDiv/`, `Sqrt/`, `Log2/`, `SignedOps/`, `Events/` and `Allowance/`) are current, byte for byte, against `forge inspect` in `ratsol-examples`; `--update` rewrites them |
| `scripts/check_openzeppelin_yul.py` | The same for the snapshots in `test/RatsolTest/MulDiv/`, `test/RatsolTest/Sqrt/` and `test/RatsolTest/Log2/`, compiled by `solc` with a checkout of OpenZeppelin Contracts 5.7.0 |
| `scripts/check_test_yul.py` | The same for the snapshots in `test/RatsolTest/SignedOps/`, `test/RatsolTest/Events/` and `test/RatsolTest/Allowance/`, compiled by `solc` alone |
| `scripts/check_specs.py` | Checks that the specification snapshots (`test/RatsolTest/*/*.spec`) are the files in `ratsol-examples/spec/`, byte for byte, and that the hash Lean computes for each is the SHA-256 that Python computes; `--update` rewrites them |
| `scripts/check_solc_json.py` | The same for the snapshots of `solc`'s standard JSON output (`test/RatsolTest/*/*.json`: AST, `storageLayout`, `methodIdentifiers`, creation and runtime bytecode), compiled with the input `forge inspect ... standardJson` gives; it also checks that the `irOptimized` of the same compilation is the Yul snapshot, byte for byte |

### Owner: proofs about the whole dispatcher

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

### Tally: Yul functions and `leave`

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

### Token: `require` with a message, and checked subtraction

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

Revert data is part of a call's outcome because the fork's Yul `revert` keeps it since `ratsol-v0.5`; before, a reverted call's outcome was only `Revert`. Limits: as for Vault (fixed fuel, well-formed calldata, Yul from a snapshot of one pinned `solc` version). The constructor, which mints the supply to the deployer, is proved separately (see [Creation code and deployment](#creation-code-and-deployment)).

### Range: packed storage, `if/else` and `assert`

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

Limits: as for Vault (fixed fuel, well-formed calldata, Yul from a snapshot of one pinned `solc` version). The layout of the four fields comes from the layout rule, which `lake exe crossCheck` compares with `solc`'s `storageLayout` (see below), and the getter theorems tie it to what the contract reports. The constructor is proved in `Constructor.lean` (see "Creation code and deployment").

### Listing: value types of several widths

`src/Listing.sol` in `ratsol-examples` is an offer by its `seller`. The `address` and a `uint96` price fill slot 0; a `uint64` expiry, a `uint8` count of extensions and a `bytes4` tag share slot 1; a `bytes32`, the hash of the terms, fills slot 2. `raise` adds to the price, `extend` writes two fields of slot 1 at once, `describe` writes the tag and the terms.

A `bytesN` has two places. In calldata, in return data and on the stack `solc` keeps it in the high bytes of the word, and in storage in the bytes of its field. Ratsol takes its value to be the number its bytes write, which is what the field holds; its word is that number times `2 ^ (256 - 8 * N)` (`SolType.encode`). The statement about a call quantifies over the values and passes their words, and the code's check that the rest of the word is 0 is decided from that form.

`test/RatsolTest/Listing/Spec.lean` writes out the statement of every function, and the kernel checks that they are the translation of `Listing.spec` (`listingSpec_translate`). `listing_meets` (`VC.lean`) is `by vc_meets`, with `maxHeartbeats` 4000000; the file builds in about four minutes, the failing runs on the mutants included. `Mutants.lean` proves that neither mutant meets the specification (`listingTruncatedPrice_fails`, `listingWrongTag_fails`).

Limits: as for Range. The constructor is run in a scenario, not proved.

### Position: signed integers

`src/Position.sol` in `ratsol-examples` keeps a profit or loss `pnl`, an `int256` in slot 0, and in slot 1 a `tick` and its limit `lower`, two `int24`, packed with the `keeper` address. `position_meets` (`test/RatsolTest/Position/VC.lean`) is `by vc_meets`: `settle(delta)` and `charge(fee)` add and subtract exactly, and revert exactly when the result is not an `int256`; `shift(by)` does the same on `int24`; `moveTick(to)` reverts exactly when `to` is below `lower`, compared as signed numbers; and each write to slot 1 keeps the other fields.

`solc` checks a signed sum by comparing it with an operand (`int256`) or with the ends of the type (`int24`), and rejects an `int24` argument that is not its own `signextend`. `vc_simp` turns these into statements on the integers the words stand for (`Ratsol/VC/Signed.lean`), the ones the specification is written with.

Control: `PositionBuggy`, whose `settle` skips the addition unless `delta > 0`, does not meet the specification: `vc_meets` proves the other functions and leaves `settle` open.

Products, quotients and remainders of signed numbers are proved for the Yul functions `solc` compiles them to (`Ratsol/Yul/CheckedSigned.lean`); `vc_meets` does not use these theorems yet. Mappings to `intN` and `intN` ghost variables are outside the subset.

### Events

A contract that emits events can be proved like any other. `log0` to `log4` append to a log that no opcode reads, so an event changes neither the storage, nor the returned bytes, nor when a call reverts. `vc_simp` runs it as a step that leaves the log as an opaque term (`Ratsol/VC/Event.lean`). What does change is memory: `solc` writes the event's data past the first three words, and it is still there when the code after the event computes the slot of a mapping entry, reverts with data or returns a word. The lemmas of `Ratsol/Yul/Words.lean` hold whatever is there, in a function and in a constructor.

`test/RatsolTest/Events/Events.sol` emits an event with each of the five opcodes, with `indexed` arguments and with no data or one or two words of it. `events_meets` (`VC.lean` there) is `by vc_meets`. Control: `EventsBuggy`, whose `transfer` emits the same events but overwrites the receiver's balance, does not meet the specification: `vc_meets` leaves `transfer` open, and the replay of a call confirms it.

### Allowances

`test/RatsolTest/Allowance/Allowance.sol` has `mapping(address => mapping(address => uint256)) allowance` next to `balances`, whose sum its specification keeps equal to `supply`. The specification reads `allowance[a][b]` with every kind of key: `approve` sets `allowance[msg.sender][spender]` and keeps every other one, `revokeForOwner` uses a key read from storage (`allowance[owner][spender]`), and `transferFrom` lowers `allowance[from][msg.sender]` and moves the balance. `allowance_meets` (`VC.lean` there) is `by vc_meets`. Control: `AllowanceBuggy`, whose `approve` swaps the two keys and whose `transferFrom` does not lower the allowance, does not meet the specification: the replay of a call confirms each bug.

Limits: a specification cannot say which events a call emits, so a contract that emits a wrong event, or none, can still be `PROVED`.

### ERC20: transfers, allowances and events together

`src/ERC20.sol` in `ratsol-examples` is an ERC-20 token with `transfer`, `approve`, `transferFrom` and the `Transfer` and `Approval` events. An allowance of `type(uint256).max` is unlimited: `transferFrom` does not lower it. `erc20_meets` (`test/RatsolTest/ERC20/VC.lean`) is `by vc_meets`: `approve` sets one allowance, `transfer` and `transferFrom` move the amount and revert exactly when they should, and no other balance or allowance changes. The specification has no invariant, so it says nothing about the constructor.

`transferFrom` branches on the allowance and on whether `from` is `to`, and writes both mappings, so its proof needs more heartbeats than those of the other examples: `erc20_meets` sets `maxHeartbeats` to 10000000, which is also the default limit of `ratsol verify`.

Control: `ERC20KeepsAllowance`, whose `transferFrom` does not lower the allowance, and `ERC20UncheckedAllowance`, whose `transferFrom` does not check the allowance, so that lowering it wraps around, do not meet the specification: the replay of a call confirms each bug.

### Proof time: hand-written proofs and `vc_prove`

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

### `mulDiv`: a 512-bit product divided by a word

OpenZeppelin's `Math.mulDiv(x, y, d)` computes `⌊x * y / d⌋` although `x * y` can need 512 bits. `call_mulDiv` (`Ratsol/Yul/MulDiv.lean`) proves what the Yul function `solc` compiles it to does, for all words `x`, `y` and `d` from any storage, memory and variables, with fuel at least 50 (a specification's call runs with 100):

- `d = 0`: it reverts with `Panic(0x12)`;
- `⌊x * y / d⌋` does not fit in 256 bits: it reverts with `Panic(0x11)`;
- otherwise it returns `⌊x * y / d⌋` and changes nothing.

Symbolic execution on arbitrary words gives the result as a word expression, and `Ratsol/Math/MulDiv.lean` proves on natural numbers that its value is the quotient: the high word of the product from its residues modulo `2 ^ 256` and `2 ^ 256 - 1`, the power of two in `d` as `d & -d`, and the inverse of the odd part by six Newton steps.

The theorem is about a function definition, not a name. It applies to a contract when the kernel checks that the contract's function table holds that definition, which `test/RatsolTest/MulDiv/Code.lean` does for two contracts compiled by `solc` 0.8.39 with OpenZeppelin Contracts 5.7.0, one for each form the theorem covers: with the check for a zero divisor inlined (`MulDivOnce`), and with a call of `wrapping_div_uint256` (`MulDivTwice`).

`vc_meets` uses the theorem by itself: when a contract's function table holds a covered definition, a call of that function is replaced by its result, and the specification can say `x * y / d`. This covers `mulDiv` with `Rounding.Ceil` too, which calls the same function and adds one when `mulmod` finds a remainder. For example, `MulDivShares` in `test/RatsolTest/MulDiv` is proved against:

```
function deposit(uint256 amount) returns (uint256) {
  reverts_if amount * (shares + 1) / (assets + 1) > type(uint256).max;
  ...
  ensures result == amount * (old(shares) + 1) / (old(assets) + 1);
  ...
}
```

The arithmetic of `vc_meets` treats `x * y / d` as one number: it knows that it is not negative and at most `x * y`, that the order of the factors does not matter, and that a product of sums can be multiplied out. A property that needs more, such as that a deposit followed by a withdrawal gives back no more than was deposited, is not proved by it.

When every caller passes the same constant, `solc` specializes the function for it, once for each combination of constants in the contract. These forms are covered too: a constant factor, as in `mulDiv(paid, 1e18, bought)`, a constant divisor, as in a fee of `mulDiv(amount, rate, 10_000)`, and both. For a constant divisor `d = 2 ^ k * o` with `o` odd, the shifts by `k` and the inverse of `o` are constants in the code. `Ratsol/Yul/MulDivConstant.lean` proves for any constants that pass a check (`Divisor.valid`: that `o` times the inverse is 1 modulo `2 ^ 256`, for example) that the call returns the quotient or reverts with `Panic(0x11)`; the kernel computes the check for each contract. `MulDivRates` in `test/RatsolTest/MulDiv` has five such functions.

Limits: a constant 1 or `type(uint256).max`, as the divisor or a factor, gives another body, which is not covered: such a contract is `UNKNOWN`. Other versions or settings of `solc`, and other versions of OpenZeppelin, can also give another definition; the kernel check then fails, and the theorem does not apply.

### `sqrt`: a square root by Newton's method

OpenZeppelin's `Math.sqrt(a)` computes `⌊√a⌋` without a loop: seven comparisons find the power of two below the root, and six steps `(x + a / x) / 2` refine it. `call_sqrt` (`Ratsol/Yul/Sqrt.lean`) proves that a call of the Yul function `solc` compiles it to returns `⌊√a⌋` for every word `a` and changes nothing, with fuel at least 50. `Ratsol/Math/Sqrt.lean` proves why six steps are enough: the distance to the root after them is bounded by a number that depends only on the first power of two, and the kernel computes that number for each of the 128 there are.

As for `mulDiv`, the theorem is about the function's definition, which the kernel checks in each contract's function table, and `vc_meets` uses it by itself. The specification language has no root. A specification says which squares the result lies between:

```
function root(uint256 a) returns (uint256) {
  reverts_if msg.value != 0;
  ensures result * result <= a;
  ensures a < (result + 1) * (result + 1);
}
```

This also covers `Rounding.Ceil`, and roots of a checked product such as `Math.sqrt(x * y)`, the first liquidity of a constant product pool (`SqrtPool`). A condition that needs the root itself, such as `supply + √(x * y)` not fitting in a word, cannot be written in a `reverts_if`.

### `log2`: a logarithm by binary search

OpenZeppelin's `Math.log2(a)` finds `⌊log₂ a⌋` bit by bit, with six comparisons and a table for the last two bits, and has no branch. The logarithm of 0 is 0. `solc` writes it into the caller when it is used once and keeps the function `fun_log2` otherwise, so there is no function definition to rely on, as there is for `sqrt`. None is needed: `Ratsol/VC/Log2.lean` has one rewrite for each word on the way, which holds whatever code computes that word, and `vc_meets` arrives at the logarithm in both forms.

The specification language has no logarithm. A specification says which powers of two the argument lies between, and what happens at 0:

```
function log(uint256 a) returns (uint256) {
  reverts_if msg.value != 0;
  ensures a == 0 ==> result == 0;
  ensures a > 0 ==> 2 ** result <= a;
  ensures a < 2 ** (result + 1);
}
```

This also covers `Rounding.Ceil`. `Math.log10` and `Math.log256` are not covered.

What the arithmetic of `vc_meets` knows of a power `b ** x` with a variable exponent is little: that it is positive for a positive `b`, that `2 ** x` fits in a word exactly when `x` is below 256, and, for a number `b`, how `b ** (x + 1)` and `b ** (x - 1)` relate to `b ** x`. The search for a counterexample gives the solver powers of a power of two only; one that depends on another power, such as `10 ** decimals`, may not be found.

### Assumption: keccak256

The semantics computes keccak256 with a C function that is opaque to the Lean kernel, so a proof knows nothing about its values. Proofs that need different keys to have different slots state what they assume as an explicit hypothesis, `MappingSlotsInjective n` (`Ratsol/Layout/Mapping.lean`): for address keys and mappings at slots below `n`, different (slot, key) pairs give different slots, and none of them is below `n`. No axiom is added, so the axiom policy is unchanged, and every theorem that relies on the assumption says so in its statement.

The hypothesis is restricted on purpose. Stated for all inputs, or for 256-bit keys, it would be false for every function, and a theorem assuming it would hold for no reason. `slotsInjective_satisfiable` proves that some function does have the property as stated. Mappings with `uint256` keys will need a weaker form.

`MappingSlotsInjective` says nothing of an entry `m[a][b]` of a mapping inside a mapping, whose slot is a hash of another entry's slot. Nor could a hypothesis about all of them: there are `2^320` pairs of addresses and only `2^256` slots. So a theorem assumes it only of the entries its specification names (`Ratsol/Layout/NestedMapping.lean`): `NestedSlotApart n p a b`, the entry's slot is neither below `n` nor the slot of an entry of a mapping at a slot below `n`, and `NestedSlotsDistinct`, for each two named entries, their slots are different unless the mappings and the keys are the same. For an entry whose keys a `forall` binds, the assumption is made inside the `forall`, for each value separately: `forall (address a) forall (address b) allowance[a][b] == …` speaks of every pair whose slot does not collide with the ones the function's specification names. So the specification of a function that writes `m[a][b]` should name that entry: of the slot of an entry it does not name nothing is assumed, and what it says of the rest of the storage may then stay `UNKNOWN`. `nestedSlots_satisfiable` proves that some function has all these properties for any list of entries.

## Specifications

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

**The language (v0).** A function has three kinds of clauses: `requires`, assumed of the storage
before the call; `reverts_if`, which says exactly when the call reverts (several are joined with
`||`); and `ensures`, which holds after a call that does not revert (several are joined with `&&`).
Expressions are made of `msg.sender`, `msg.value`, the parameters, the state variables (a packed
variable is read as its own field), `m[k]` for a mapping from `address` to `uint256`, `m[a][b]` for a
mapping from `address` to such a mapping, `old(e)` (the
value of `e` before the call, in `ensures`), `result` (the single return value), `forall (T x) e`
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
same size, and has no literals. A `constant` of the contract has no name in a specification: write its
value. A key of `m[a][b]` is `msg.sender`, a parameter, a state variable or,
in `ensures`, a variable of a `forall`; an invariant cannot read `m[a][b]`, and `sum` is only of a
mapping from `address` to `uint256`. Not in v0: revert data, events, several return values, other mappings
and calls. A specification names its contract (`spec Owner`) and specifies every function the
contract's dispatcher selects, public getters included, exactly once; anything else is an error, so an
empty specification is not met by every contract.

**Invariants and ghost variables.** `invariant e;`, next to the functions, states a property of the
storage that every call must keep. `sum(m)` is the sum of a mapping's values over every address,
on integers. `ghost uint256 x = n;` declares a ghost variable: a value that is not in the storage,
`n` at deployment, that a function changes with `update x = e;` (read like `ensures`, with `x` its
value before the call) and keeps when it has no `update`. A ghost variable is read only in
invariants and updates, and an invariant reads only the state: the storage, the sums and the ghost
variables, not `msg.sender`, `msg.value`, parameters, `result` or `old`. For example:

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

**What a specification means.** `Ratsol.Spec.translate` gives one Lean statement per function: for
any storage, caller, `msg.value` and arguments of the declared types (well-encoded calldata), if
`requires` holds, then the call reverts if `reverts_if` holds, and otherwise it ends normally (with a
return value that fits the declared type, if there is one) and `ensures` holds of the storage before
and after the call. For a contract with a mapping, each statement assumes `MappingSlotsInjective n`,
with `n` the number of slots its variables use, and a function's statement assumes the same of the
slots of the entries `m[a][b]` its clauses name (see "Assumption: keccak256"). With an invariant,
each statement also quantifies over the ghost variables' values before the call, assumes the
invariant before the call, and asks for it after a call that does not revert, with the ghost
variables updated. That a deployment establishes the invariant is a separate statement about the
creation code (`Checked.initStatement`); together they say that the invariant holds after the
deployment and after every specified call. `Establishes i params deploy text` says that a deployment
`deploy`, with constructor parameters of the types `params`, establishes the invariant of `text`;
`establishes_goal` turns it into that statement, unfolded, so that it can be proved from what is
known about the contract's creation code. `params` is part of the statement, not read from the
contract: a list that does not match the constructor gives a statement about other arguments.
`DeploymentEstablishes` is the statement for the deployment `solc`'s output gives (see "Creation code
and deployment"). `vc_meets` proves the functions' statements with an invariant as
it proves the others; for a sum over a mapping after the call, it relates the sum to the one before
the call, write by write (`vc_sum_facts`), so that an invariant such as `sum(balances) == total` is
kept by arithmetic. `Meets i code text`
says that `text` is a valid specification for the interface `i` and that every statement holds for
`code`. The parser, the name resolution and the translation are written with structural recursion,
so the kernel can run them.

**How each example is checked** (`test/RatsolTest/<Example>/Spec.lean`):

1. The kernel checks that the translation of the example's specification is exactly a list of
   statements written out in the file, with the same notions as the theorems about the dispatcher
   (`ownerSpec_translate`, ...). A reader can check those statements instead of the translator.
2. Each statement is proved, so the contract meets its specification (`owner_meets`, ...):
   `vc_meets` proves it by symbolic execution, from the specification alone and with no reasoning
   specific to the contract (`<Example>/VC.lean`).
3. The same specification is proved false for each mutant (`ownerBuggy_fails`, ...): it catches
   every bug the mutants were written for.
   Position and ERC20 have no `Spec.lean`: step 2 is all the kernel checks for them, and the replay
   of a call shows that each of their mutants breaks the specification (see "Counterexamples").
4. For the four specifications with an invariant, a separate theorem proves that the deployment
   establishes it (`vaultDeployEstablishes`, `tallyDeployEstablishes`, `tokenDeployEstablishes`,
   `rangeDeployEstablishes` in `<Example>/Constructor.lean`), stated with `Establishes`: after
   `establishes_goal`, it follows from the storage the deployment leaves and from a deployment
   with a value reverting (`*DeployStorage`, `*DeployValueReverts`, see "Creation code and
   deployment"). With step 2, the invariant holds after the deployment and after every specified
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
| ERC20 | `approve`, `transfer`, `transferFrom`, `balanceOf`, `allowance`, `totalSupply` | ERC20KeepsAllowance (`transferFrom` does not lower the allowance), ERC20UncheckedAllowance (`transferFrom` does not check the allowance) |

**The hash.** A report names a specification by `specHash`: the SHA-256 of the file's bytes, computed
in Lean. `lake exe specCheck` checks each example's specification against its interface and prints
the hash; `scripts/check_specs.py` checks that the snapshots here are the files in
`ratsol-examples`, byte for byte, and that Lean's hash is the one Python's `hashlib` computes. As for
the Yul snapshots, `lakefile.lean` declares the `.spec` snapshots as an input of the test library.

**Tally's invariant.** Tally's specification states that the counts add up to the total. Each of its
statements assumes the invariant before the call and asks for it after, and `tallyDeployEstablishes`
(`Tally/Constructor.lean`) proves that the deployment establishes it: every count and the total start
at 0 (under `MappingSlotsInjective 3`, no count shares `cap`'s slot). Together they say that the
counts add up to the total after the deployment and after every specified call. `ratsol-core` proves
the deployment part on its own, for any `cap`, and reports Tally as `PROVED` (see "Verifying a
contract").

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

Limits: as for the proofs they come from (fixed fuel, well-formed calldata, Yul from a snapshot of
one pinned `solc` version). `frozen == old(frozen)` compares two bools, so it says the stored
byte is still zero or still non-zero. A statement covers calls with the selector of a specified
function. Calls with an unknown selector or short calldata are left to separate theorems (in Owner's
`Dispatcher.lean` and the `Calldata.lean` of Vault, Tally, Token and Range); `receive` and `fallback`
cannot be specified yet, so `ratsol-core` refuses a contract that has one, and one whose source reads
calldata besides its parameters. The type in `returns (T)` is not compared with the contract's: a
wrong one changes what the statements say about the return data, so they become unprovable or weaker
than intended.

## Storage layout and selectors, checked against `solc`

A theorem about a contract names storage slots and function selectors as numbers. If a number is
wrong, the theorem still holds, but about the wrong thing: a property of a slot nobody writes, or of
calldata that calls another function. Three layers keep these numbers honest.

1. **The rule in Lean.** `Ratsol.Layout.layout` places the state variables of the supported subset
   as Solidity does: in declaration order, packing value types into a slot while they fit, and a
   slot of its own for each mapping (`m[k]` itself lives at `mappingSlot p k`). Its result is proved
   to keep variables apart: no two share a byte, and none shares a mapping's slot. Each example's
   `Interface.lean` lists its state variables, and a theorem checked by the kernel states the slots
   and offsets `layout` gives them. Range's proofs use the fields themselves, proved equal to that
   layout (`fields_layout`); the other examples' proofs write their slots as numerals, the same
   numbers that theorem states, and the getter theorems (layer 3) tie them to the contract.
   `Ratsol.Abi.signature` and `getterParams` build the canonical signatures of functions and getters.
2. **The cross-check.** `scripts/check_solc_json.py` keeps a snapshot of `solc`'s standard JSON output
   next to each Yul snapshot, with the AST, `storageLayout` and `methodIdentifiers`, and checks that
   the same compilation produces the Yul snapshot the proofs run on.
   `lake exe crossCheck` reads each snapshot and compares, line by line: the layout Lean computes
   from the declarations in the AST with `storageLayout` (name, type, slot, offset, size); the
   selector Lean computes for each external or public function and getter with `methodIdentifiers`,
   and both lists of functions with each other; and the example's hand-written variables and
   selector constants with the same output. Selectors are hashed with the native keccak256 the
   semantics uses, which the kernel cannot run, so this layer is a check by two independent
   implementations, not a proof.
3. **Getters.** For each public variable, a theorem runs its getter on the whole dispatcher with
   symbolic storage and states that it returns the value at the slot (or field) the proofs use. A
   wrong layout would make that theorem fail. These statements are written by hand today, and
   proved by `vc_prove`, for every example except Receiver, whose getters only run in its concrete
   scenarios.

Reading `solc`'s output is strict: a base contract, a storage base slot set with `layout at`, an
`immutable` or `transient` variable, or a type outside the subset is an error, so no variable or
function is left out of the comparison. A `constant` may have any type: it takes no storage, since
`solc` writes its value where it is used, and only the getter of a `public` one is compared.

## Reading `solc`'s Yul

The proofs run on the Yul that `solc` actually produced. `Ratsol.Yul.readRuntime` takes `solc`'s `irOptimized` output as text, comments and object notation included, and returns the runtime contract as EVMYulLean's AST, in four steps:

1. **Lex and parse** (`Lexer.lean`, `Parser.lean`) into a syntax tree (`Cst.lean`) that keeps every distinction the text makes: a declaration and an assignment differ, literals keep their spelling, function definitions stay where they are written.
2. **Round trip** (`Print.lean`, `RoundTrip.lean`): the tree is printed again and must equal the text after removing comments and whitespace (one space is kept between two words; string literals stay byte for byte). A parser that dropped, added, reordered or regrouped code fails here.
3. **Pick the object**: for the runtime contract, the single object nested in the outer one (`C_deployed`); for the creation code (`readCreation`), the outer object's own code.
4. **Lower** (`Lower.lean`) to EVMYulLean's AST: function definitions move to the contract's function table, builtins are resolved with the table of EVMYulLean's own Yul notation, `memoryguard(n)` becomes `n` (it returns its argument), and literals become words (string literals left-aligned, at most 32 bytes).

Any input outside what is supported is an error, never a partial result; lexing and parsing errors give a line and column. Not supported: types on identifiers, non-ASCII bytes outside comments, `for` loops with a non-empty initializer (`solc`'s optimizer moves initializers out of loops), and builtins that EVMYulLean's notation does not name (`create`, `create2`, `setimmutable`, `loadimmutable`, `linkersymbol`, `verbatim`, `pc`, `difficulty`, `clz`), and `extcodecopy` and `extcodehash`, which the notation names but the Yul semantics does not run (before the fork's `ratsol-v0.6` such a builtin returned an empty state instead of an error). The builtins that read the bytes of the code being run (`codesize`, `codecopy`, `datasize`, `dataoffset`, `datacopy`) are accepted only in creation code: the semantics takes those bytes from the execution environment, which a deployment fills in (`Ratsol/Yul/Deploy.lean`) and a call does not. Calls of functions defined nowhere in the code, functions defined twice and duplicate `switch` cases are rejected too. Not checked, as `solc`'s output always gets them right: the number of arguments and return values of calls, and Yul's scoping (a call is accepted if the function is defined anywhere in the code, a variable is not checked to be declared). A builtin the notation names may still be unimplemented in the semantics (`extcodesize`, for example, is an error when run).

**What is checked, and by whom.** Everything above is written with structural recursion, so the Lean kernel can run it. The examples use this:

```lean
def ownerYul : String := include_str "Owner.yul"            -- snapshot of solc's output
def ownerCode : YulContract := yul_runtime% ownerYul        -- the parser, run while elaborating
theorem ownerCode_read : readRuntime ownerYul = .ok ownerCode := by kernel_rfl
```

The theorem is checked by the kernel evaluating the parser on the snapshot, so neither the `yul_runtime%` elaborator nor compiled code is trusted for it. Kernel time grows faster than the text: 1–2 s for each example (2–4 KB), 5 s for a 10 KB `irOptimized` output, and 66 s for a 35 KB unoptimized output with 110 functions. What stays trusted is the parser and the lowering themselves, as definitions. They are cross-checked in two ways: the round trip above covers the parser, and the lowering is compared with EVMYulLean's notation, an independent translation from text to AST, on the six example contracts (their old hand-pasted code, removed now, was equal to the parser's result) and on all 49 differential test programs, which cover loops, `break`, `continue`, `leave` and functions with several return values (`test/RatsolTest/Parser/DiffPrograms.lean`).

Snapshots (`test/RatsolTest/*/*.yul`) are compared with `solc`'s current output by `scripts/check_yul.py` (those in `MulDiv/`, `Sqrt/` and `Log2/` by `scripts/check_openzeppelin_yul.py`, and in `SignedOps/`, `Events/` and `Allowance/` by `scripts/check_test_yul.py`), which are not part of `lake build`. Lake does not see files read with `include_str`, so `lakefile.lean` declares the snapshots as an input of the test library: changing one rebuilds the tests.

## Creation code and deployment

`solc`'s `irOptimized` output holds the creation code too: the code of the outer object, which runs the constructor and returns the runtime bytecode. `Ratsol.Yul.readCreation` reads it as `readRuntime` reads the runtime object, and `yul_creation%` defines it while elaborating; Owner, Tally, Token, Range and Vault have it, with a theorem checked by the kernel as for the runtime code.

Creation code reads its own bytes. `codesize()` is the length of the creation bytecode plus the constructor arguments, which `codecopy` reads from the end of the code; `datasize("C_deployed")` and `dataoffset("C_deployed")` locate the runtime object in the creation bytecode, and `datacopy` copies it to memory for `return`. The Yul AST has no bytes, so since `ratsol-v0.6` the fork's Yul semantics takes them from the execution environment (`ExecutionEnv.codeBytes`, `ExecutionEnv.dataObjects`), and `Ratsol.Yul.deployStateWith` fills them in (`Ratsol/Yul/Deploy.lean`):

- the code's bytes are `solc`'s creation bytecode (`evm.bytecode.object`) followed by the ABI-encoded arguments;
- the data objects come from `solc`'s creation and runtime bytecode (`evm.deployedBytecode.object`) of the same compilation: the creation object is the whole creation bytecode and the runtime object its suffix. `solc` places the runtime object at the end of the creation bytecode; this is checked (`creationObjects`), and anything else is an error.

A deployment succeeds when the creation code returns exactly `solc`'s runtime bytecode. The calls after it run the runtime AST that `readRuntime` reads from the same `irOptimized` output, on the storage the constructor left. Trusted here: that this AST is the meaning of those bytes (`solc` compiled both from one source in one compilation), and the numbers `datasize` and `dataoffset` give, which come from `solc`'s bytecode and not from Lean.

The concrete scenarios deploy the examples with constructors this way (`test/RatsolTest/Deployment.lean`): Owner sets the deployer as owner and rejects a value, Tally stores its cap and rejects a constructor argument shorter than a word, Token mints the supply to the deployer, and Range starts at `[start, start]` with the deployer as keeper. The Foundry tests in `ratsol-examples` deploy them the same way on the EVM and check the same outcomes, and the differential test compares creation code with the EVM on small objects (see below).

The deployments of Owner, Tally, Token, Range and Vault are also proved for any caller and any constructor argument (`test/RatsolTest/*/Constructor.lean`); Vault has no constructor of its own, so its creation code only rejects a value and returns the runtime object. `deploy_exec` runs the creation code symbolically on `deployStateWith`, with the creation bytecode from the snapshot followed by a symbolic argument word, and the memory lemmas of `Ratsol/Yul/CodeCopy.lean` take apart the memory it leaves, built from concrete bytes of the code and the symbolic argument. Each data object the proofs use is checked by the kernel against `creationObjects` on the snapshot's bytecode (`ownerObjects_read`, ...). Without value:

- `ownerDeployCode`, `tallyDeployCode`, `tokenDeployCode`, `rangeDeployCode`, `vaultDeployCode`: the creation code returns exactly `solc`'s runtime bytecode, so the code the account holds is the one the runtime theorems are about, up to the trusted link between those bytes and the runtime AST above.
- `ownerDeployStorage`: slot 0 holds the caller (the owner is the deployer), and every other slot is 0.
- `tallyDeployStorage`: slot 2 holds the constructor argument `cap`, and every other slot is 0: every count and the total start at 0.
- `tokenDeployStorage`: `totalSupply` and the deployer's balance (`mappingSlot 0 caller`) hold the constructor argument, and every other slot is 0. This needs no assumption about keccak256.
- `rangeDeployStorage`: slot 0 holds the constructor argument `start` as both `low` and `high` (`start * 2 ^ 128 + start`), slot 1 holds the caller as `keeper` with `frozen` clear, and every other slot is 0.
- `vaultDeployStorage`: the storage is empty, so every balance starts at 0.
- `tallyDeployEstablishes`: the deployment establishes the invariant of `Tally.spec`, that the counts add up to the total (`Establishes`, proved with `establishes_goal` from `tallyDeployStorage` and `tallyDeployValueReverts`). This one assumes `MappingSlotsInjective 3`, as the specification does: the sum reads every address's slot, and none of them may be `cap`'s.
- `tokenDeployEstablishes`: the deployment establishes the invariant of `Token.spec`, that the balances add up to the total supply (`Establishes`, proved with `establishes_goal` from `tokenDeployStorage` and `tokenDeployValueReverts`). This one assumes `MappingSlotsInjective 2`, as the specification does: the sum reads every address's slot, and only the deployer's may hold a value.
- `vaultDeployEstablishes`: the deployment establishes the invariant of `Vault.spec`, that the balances are what was deposited and not withdrawn, with both ghost variables at 0 (from `vaultDeployStorage` and `vaultDeployValueReverts`). The empty storage has no balance that is not 0, so this needs no assumption about keccak256, although the statement carries `MappingSlotsInjective 1` as the specification does.
- `rangeDeployEstablishes`: the deployment establishes the invariant of `Range.spec`, that the range is not empty (from `rangeDeployStorage` and `rangeDeployValueReverts`): `low` and `high` both hold `start`. Range has no mapping, so nothing is assumed about keccak256.

With any value, each deployment reverts (`ownerDeployValueReverts`, ...): the constructors are not payable. Range's constructor argument is a `uint128`, so `rangeDeployCode` and `rangeDeployStorage` take a `start` below `2 ^ 128`; with a larger word the deployment reverts (`rangeDeployStartReverts`). That check decides a branch, so `deploy_exec` is given the argument word that `mload` reads while it runs, where the other proofs take the memory apart afterwards. Limits: the constructor arguments of Tally, Token and Range are exactly one word, as `solc`'s ABI encoder writes them (that a shorter one reverts is checked for Tally by the scenarios and the Foundry tests; extra bytes are not covered).

These proofs write each deployment out by hand. `Ratsol.Spec.deployment` (`Ratsol/Spec/Deployment.lean`) gives it for any contract, from the `irOptimized` text and the creation and runtime bytecode, with the arguments encoded by `abiWords`, and `DeploymentEstablishes i params yul creation runtime text` is the theorem about it: the types `params` are value types, every deployment, for any caller, value and arguments of these types, ends normally or reverts, and one that ends normally leaves the invariant of `text` true. The first two parts matter because `Establishes` speaks only of deployments that end with some storage: one that always runs out of the interpreter's fuel would satisfy it, and so would any deployment if `params` named a type no argument has, such as a mapping.

`vc_deployment` (`Ratsol/VC/Deployment.lean`) proves this theorem with nothing written for the contract. `vaultDeploymentEstablishes` is Vault's, for the invariant of `Vault.spec`, `tallyDeploymentEstablishes` Tally's, for any `cap`, `tokenDeploymentEstablishes` Token's, for any `supply`, and `rangeDeploymentEstablishes` Range's, for any `start`. It runs the creation code with the same symbolic execution as `vc_meets`, from the empty storage, where every slot and the sum of every mapping are 0; the check that no value is sent is one more branch. An invariant that does not hold after the deployment leaves a goal open, and the tactic fails with it. The arguments are followed from the code's bytes through `codecopy` and `mload` by general lemmas (`Ratsol/Yul/ConstructorArgs.lean`, `Ratsol/VC/ConstructorArgs.lean`), whatever the size of the bytecode and the number of arguments. A constructor may also write entries of a mapping, as Token's does with the deployer's balance: the slot is computed in front of the arguments in memory, and each write changes the sum of the mapping as it does in a function. An argument narrower than a word is checked by the ABI decoder first, and one that does not fit reverts. Several fields may be packed into one slot, as Range's `low` and `high` are, from arguments, checked sums of them and constants. `ratsol-core` uses the tactic for a specification with an invariant (see "Verifying a contract"); with the option `ratsol.vc.jsonReport`, the tactic logs its result as JSON for it. In a file that imports the solver, it runs without lean-smt's simp lemmas and needs `set_option Elab.async false in`, as `vc_meets` does.

What `DeploymentEstablishes` does not say:

- that the code returned is `solc`'s runtime bytecode: the invariant is about the storage, and the `*DeployCode` theorems prove the code for the examples;
- that a deployment succeeds: a constructor that always reverts establishes any invariant;
- that `params` are the constructor's parameters: `readConstructorParams` reads them from the AST of the same compilation, outside the theorem. Only value types are supported (`uintN`, `bytesN`, `address`, `bool`); any other parameter, such as a `string` or an array, is refused with the reason.

## Testing the semantics

Every proof here is only as good as the Yul semantics it runs on, so the semantics is tested against the EVM.

**Differential test.** `difftest/run.sh` runs 55 small Yul programs and 10 deployments of creation code on both sides and compares status, return data (or revert data, or the deployed code) and storage:

1. `lake exe yulDiff` runs each program (`test/RatsolTest/Diff/`) on EVMYulLean and prints, as JSON, the program's source text, the transaction and the outcome. The programs are written with `<yul ... >`, which keeps the exact text the AST was elaborated from, so a mistake in the translation from text to AST is caught too.
2. `difftest/gen.py` compiles each text with the pinned `solc` (strict assembly, `cancun`, no optimizer) and writes one Foundry test per program.
3. `forge test` runs the bytecode on the EVM with the same storage, caller, value and calldata, and fails on any difference. Storage slots the EVM writes, or that were set before the call, must hold 0 unless EVMYulLean lists them. A revert's data is compared too.

Creation code reads its own bytes, so the Lean side of a deployment needs the bytecode `solc` assembles. Each creation case (`test/RatsolTest/Diff/Creation.lean`) is a Yul object `C` with a nested object `C_deployed`, as `solc` writes them. `lake exe yulDiff objects` prints the objects, `difftest/compile_objects.py` compiles each object and its nested object alone, and `lake exe yulDiff` runs the deployment with that bytecode followed by the constructor arguments (data objects from `creationObjects`). The Foundry test deploys the same bytecode with `create`, from the same caller with the same value, and compares the deployed code (`EXTCODECOPY` of the new contract against what the creation code returned in Lean), the new contract's storage and any revert data. The cases cover what `solc`'s constructors do: reading a constructor argument from the end of the code (and reverting when it is too short), `codesize`, `datasize`, `dataoffset` and `codecopy` past the end of the code, returning the runtime object or a part of it, `callvalue`, a revert with data, and `stop` (no code deployed).

The programs cover the patterns in `solc`'s output: `switch` with and without `default` (also inside loops), `for` with `break` and `continue`, `leave`, functions with several return values, recursion, right-to-left argument evaluation, arithmetic and bit operations at their edge cases, `solc`'s reads and writes of packed fields, memory, `mcopy` and `calldatacopy` (overlapping, and past the end of their source), calldata, storage, transient storage, `keccak256`, the call environment, revert data (with `solc`'s `Panic` and `Error(string)` layouts), and `invalid`.

On the fork at `ratsol-v0.3`, 8 of the 43 programs the test had then disagreed with the EVM. They exposed three bugs, all fixed in the fork: statements after `break`, `continue` or `leave` still ran (and a later `sstore` failed with `StaticModeViolation`), the `<s ... >` notation gave a `switch` without `default` the default `{ break }`, and the notation did not know `stop`, `mstore8`, `tload`, `tstore` and other builtins. The fork's `docs/INTERPRETER-REVIEW.md` describes them and the rest of a review of the interpreter. Until `ratsol-v0.5`, Yul `revert` also dropped its revert data, so the test could not compare it; the fork now keeps it, and five programs revert with non-empty data.

**Receiver example.** `solc` places `receive` and `fallback` after the selector `switch`, which has no `default`: exactly the path of those bugs. `lake exe receiverScenarios` runs the same eight scenarios as the Foundry tests in `ratsol-examples`; on `ratsol-v0.3` only 2 of them passed.

## Verifying a contract

`lake exe ratsol-core` is the Lean side of `ratsol verify` in [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli). The CLI compiles the contract once with `solc`, then runs from this repository:

```bash
lake exe ratsol-core verify --solc-output out.json --contract Owner --spec Owner.spec \
  --work-dir work/ --output result.json [--max-heartbeats 10000000] [--cvc5 path/to/cvc5] \
  [--source-dir .]
```

`out.json` is `solc`'s standard JSON output, unchanged. It must hold the AST and, for the contract, `irOptimized`, `storageLayout`, `evm.methodIdentifiers`, `evm.bytecode.object`, `evm.deployedBytecode.object` and `metadata`. `ratsol-core` then:

1. Checks the output and the specification (`Ratsol/Verify/Input.lean`). `solc` must report no errors. The contract must be compiled by `solc` 0.8.39 via IR for Cancun, as its metadata records. Its declarations and its Yul must be in the supported subset, it must have neither `receive` nor `fallback`, since a specification cannot say what they do, its source must not read calldata itself (`msg.data`, or `calldatasize`, `calldataload` or `calldatacopy` in inline assembly), since the theorem is about calls with exactly a function's arguments, and its Yul must not depend on what the model leaves out, nor have loops or recursion (see below). Lean's storage layout and selectors must agree with `solc`'s, and the specification must check against the contract's interface. Otherwise the result is `ERROR` or `UNSUPPORTED`.
2. Hashes the specification and the Yul (SHA-256) and the creation and runtime bytecode (keccak256).
3. Writes the Yul and the specification into `work/`, byte for byte, together with a Lean file. That file reads them with `include_str` and proves `Verified interface yul spec` (`Ratsol/Spec/Verified.lean`): the runtime code the parser reads from the Yul text meets the specification text. It proves it with `contractCode_read` (`kernel_rfl`) and `vc_meets`. If the specification has an invariant, `solc`'s output is written into `work/` too, and the file also proves `DeploymentEstablishes interface params yul creation runtime spec` with `vc_deployment` (see "Creation code and deployment"), with the bytecode read from that output (`solc_bytecode%`) and the types of the constructor's parameters from its AST. Nothing from the input is written into the Lean file except as string literals, so a source unit's name cannot change what the file says.
4. Runs `lean --json` on that file, with the Lean and the `LEAN_PATH` that `lake exe` provides, and with cvc5's library loaded (`--load-dynlib`): `vc_meets` tries to close the goals symbolic execution leaves open with the SMT solver (`ratsol.vc.solver`). The result is `PROVED` only if Lean exits with 0 and reports no error, every function is reported proved, the theorem depends on the standard axioms only, the same holds of the theorem about the deployment if the specification has an invariant, and `leanchecker` accepts the file's declarations: since the solver's native code runs in the process that checks the proof, `lean` also writes the file's `.olean`, and `leanchecker` replays its declarations through the kernel in a process that does not load that library. Otherwise it is `UNKNOWN`, with the open goals of each function and of the deployment and, in the reason, why the solver did not close a function's goals or why the deployment is not proved. If the files cannot be written, Lean cannot be started, or cvc5's library is not found next to the packages in `LEAN_PATH` (build with `lake build`), the result is `ERROR`.
5. If the result is `UNKNOWN` and `--cvc5` is given, looks for a counterexample to each open function (`Ratsol/Verify/Disprove.lean`, see [Counterexamples](#counterexamples)): it gives the SMT query of each open goal to `cvc5`, with a time limit of 10 seconds, reads the call from the model and replays it. The first call the replay confirms is the function's counterexample, and the result is `DISPROVED`. A query without a model (`unsat`, `unknown`, out of time) is skipped. If `cvc5` cannot be run, the search stops, and the reason says why; a counterexample found before is kept. The queries are written into `work/` too.

The result is written to `result.json` in the form of `schema/verify-result.v1.schema.json`. `schema/README.md` describes every field. Owner takes about 20 seconds, `leanchecker` included, and up to 3.2 GB of memory.

**What the model leaves out.** A theorem holds for every storage, caller, value and calldata, but the rest of the state it runs in is fixed: one account, at one address, with balance 0, in a default block and transaction. A verdict on code that reads the rest would hold for those defaults only. For example, a correct contract with `require(block.timestamp >= 1)` would be `DISPROVED`, because the replay runs at timestamp 0. So a contract is `UNSUPPORTED` if its runtime or its creation code uses one of these:

- block data: `timestamp`, `number`, `chainid`, `coinbase`, `prevrandao`, `gaslimit`, `basefee`, `blobbasefee`, `blockhash`;
- transaction data: `origin`, `gasprice`, `blobhash`, `gas`, and `tload`, since transient storage keeps what earlier calls of the same transaction wrote;
- accounts: `balance`, `selfbalance`, `extcodesize`, `extcodecopy`, `extcodehash`, and `address`, since the contract's address is one fixed number in the model, which no deployment has;
- `call`, `callcode`, `staticcall`, `delegatecall`, `create`, `create2` and `selfdestruct`.

The parser does not accept `extcodecopy`, `extcodehash`, `create` and `create2`. It accepts the others, so the differential test can still run them.

**Loops and recursion.** The semantics runs them, but the proofs do not go through them, so a contract whose runtime code has a loop or a function that calls itself is `UNSUPPORTED` too, if the source has it. `solc` also writes loops of its own, for `**` and to copy arrays; they do not make a contract `UNSUPPORTED`, but the result can be `UNKNOWN`. In creation code they matter only if the specification has an invariant, since only then there is a theorem about the deployment. Inline assembly is not refused as such: OpenZeppelin's `mulDiv` uses it and is proved.

**What a reason names.** Nothing is refused that the Yul does not have, so a library's function with a loop does not matter to a contract that does not call it. The reason names what the source has instead, from the AST (`Ratsol/Solc/Constructs.lean`), with its file and line: `` `sha256` (src/Vault.sol:12) `` rather than the builtins `gas` and `staticcall`. A declaration outside the subset, such as a `string` variable, has its place in the reason too. `solc`'s output has byte offsets but not the text of the sources, so the lines need `--source-dir`, the directory `solc` ran in. Without it, or if a file cannot be read there, the reason has the file alone. A builtin that nothing found in the source accounts for is named as it is in the Yul.

## Starting a specification

`ratsol spec new` in `ratsol-cli` runs, on the same output of `solc`:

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

- A parameter that a specification cannot name as Solidity does (it has no name, or the name is a keyword of the specification language, has a `$` or is a state variable's) is called `arg0`, `arg1`, ... by its position.
- A function that returns several values, or one that is not a `uintN`, a `bytesN`, an `address` or a `bool`, gets a comment with the types in place of `returns (T)`.
- `receive` and `fallback` have no selector and are not listed: the specification language does not cover them yet.

## Closing open goals with an SMT solver

Symbolic execution (`vc_loop`) closes a path with `vc_omega`, which decides linear arithmetic. Of a product of two unknowns, or a quotient by one, it knows only simple bounds: a goal that needs more stays open. With the option `ratsol.vc.solver` and `Ratsol/VC/Solver.lean` imported, `vc_meets` gives each such goal to `vc_solver`, which asks cvc5 through the `smt` tactic of lean-smt: when cvc5 finds the negation of the goal unsatisfiable, lean-smt rebuilds its proof as a Lean proof. `vc_solver` checks that proof with the kernel at once, as an auxiliary theorem, and only then closes the goal. Nothing the solver says is trusted: a proof the kernel rejects, or one with steps lean-smt could not rebuild, does not close the goal, and the goal stays open with the reason. `ratsol-core` turns these reasons into the result's `reason`, so an `unsat` answer without a checked proof is `UNKNOWN`, never `PROVED`. cvc5 has 10 seconds for one goal (`ratsol.vc.solverTimeout`), and the steps in Lean have their own heartbeats (`ratsol.vc.solverHeartbeats`), within what is left of `maxHeartbeats`: running out of them leaves the goal open with that reason, and the rest of the proof as it was.

lean-smt reads first-order goals on `Nat`, `Int`, propositions and functions on them, so `vc_solver` first puts the goal in that form, by steps that only make it stronger: it simplifies it as `vc_leaf` does, reads storage through a function from slot number to word (`storageNat`) and the slot of a mapping entry through a function of numbers (`entryNat`), adds the bound of each word read and, under `MappingSlotsInjective n`, what collision freedom says of each pair of entries the goal mentions, turns every other term that is not arithmetic (an address, a word) into a variable with its bound, and drops the hypotheses that are still outside the solver's language. Powers of two are written as literals, and addresses and words are never given to lean-smt as `Fin` or `UInt256`, which it does not translate.

lean-smt imports much of Mathlib, whose simp lemmas change what `simp` does in the steps of symbolic execution: with them, goals of Token's `transfer` and Range's `frozen()` that the steps close without the solver would stay open. So in a file that imports the solver, `vc_meets` runs its steps with the default simp set of a file without lean-smt, and only `vc_solver` with the full one: importing the solver never leaves open a goal that the steps close without it. A tactic can change the simp set only in a declaration that is not elaborated in parallel with the rest of the file, so there `vc_meets` needs `set_option Elab.async false in` before the declaration (the file `ratsol-core` writes has it), and fails with an error that says so without it.

`test/RatsolTest/VC/Solver.lean` tests it on `Square`, a contract written by hand whose function returns its `uint128` argument, with a specification asking `result * result <= type(uint256).max`: `vc_meets` alone leaves the goal open, and with the solver it proves the specification with the standard axioms only. It also tests goals in the form `vc_meets` leaves them (a product of storage words, entries of a mapping under collision freedom), a false goal (the solver finds a model), two goals whose proof lean-smt rebuilds wrongly (`x ≤ y → x * x ≤ y * y`, and `solc`'s check `y ≤ (2^256 - 1) / x` before a multiplication), which the kernel rejects, so they stay open, and `Square` with the solver's heartbeats used up, whose goal stays open with that reason. Token and Range are proved with the solver imported and asked for, as in the file `ratsol-core` writes. `test/RatsolTest/VC/Meets.lean` checks that without `Ratsol/VC/Solver.lean` imported, the option leaves the goals open with a reason that says so.

On the examples in `ratsol-examples`, with the default heartbeat limit, Owner, Listing, Position, ERC20, Vault, Tally, Token and Range are `PROVED`, the last four with their invariants: every function keeps the invariant, and the deployment establishes it. With `--cvc5`, each of the eleven mutants that has a specification is `DISPROVED`.

## Counterexamples

A function's theorem (`Ratsol/Spec/Statement.lean`) is about every call: every storage, caller, value and well-encoded arguments. A counterexample is one call on which it fails, and `replay` (`Ratsol/Replay/Replay.lean`) decides whether a call is one:

1. It builds the storage from the words the counterexample gives, by slot or by mapping entry, whose slot is computed with keccak256 as the semantics computes it. Every other slot holds 0.
2. It runs the call on the semantics exactly as the statement does (`Ratsol.Spec.call`).
3. It evaluates the specification on the call (`Ratsol/Replay/Eval.lean`): the invariant, `requires`, then `reverts_if` before the call, and after a call that did not revert, the returned value, `ensures` and the invariant, with the ghost variables updated. The counterexample gives the ghost variables' values before the call.

The verdict is `violated` when the call breaks the statement: `reverts_if` holds and the call did not revert, or it does not hold and the call reverted, failed in another way, returned no value of the function's type, or ended with `ensures` or the invariant false. `replay_violated` proves that such a verdict refutes the statement, so a counterexample needs no trust in how it was found. The verdict is `holds` when the call meets the statement, `not a call` when an argument is not a value of its type, the counterexample does not give each ghost variable a value, the slots of the entries `m[a][b]` the specification names collide, or the invariant or `requires` does not hold before the call, and `unknown` when a clause cannot be evaluated on the call or the call runs out of fuel. The fuel (100) is a bound of the semantics, not of the EVM: a call with a long loop or a deep recursion that uses it up may still meet the specification on the EVM, so it is no counterexample. `sum(m)` is computed from the slots of the storage, if each is a static slot, the entry of a mapping for one of the candidates below, or the entry of a mapping inside a mapping for two of them (`Ratsol/Replay/Sum.lean`): under the collision freedom of keccak256, no other address can have an entry in it, so the sum is the sum of those entries. With any other slot in the storage, the sum cannot be evaluated. A clause cannot be evaluated either with `forall` over a large type such as `address`: it is decided false when one of its candidates (the caller, the arguments, the mapping keys of the storage, and any witness the counterexample gives) falsifies it, and is otherwise unknown. So on a correct contract, a specification with such a `forall` in `ensures` gives `unknown`, never `holds`. After a call that did not revert, `ensures` and the invariant must both hold, so a call after which the invariant is false is `violated` even if such an `ensures` cannot be decided.

`replay` runs as compiled code, with keccak256 from the semantics' FFI, not in the kernel: what is trusted for a `violated` verdict is that this code computes `replay` correctly. For a contract with a mapping, the theorem assumes collision freedom of keccak256 on the mapping's slots (`MappingSlotsInjective`), and so does `replay_violated`, since the value of a sum depends on it: a counterexample refutes the function's statement, and so the theorem, as long as keccak256 has no collision there. For the entries `m[a][b]` of a mapping inside a mapping, it assumes the same for every two keys among the candidates of the call (`NestedSlotsApart`).

To find a candidate, `vc_meets` writes each open goal as an SMT-LIB query (`Ratsol/VC/Smt.lean`) in its JSON report: the goal's hypotheses and the negation of its conclusion, on integers with the bounds of words and addresses, the storage before the call as an uninterpreted function `sw` from slot to word, and mapping slots as an uninterpreted function `ms` that is injective on the slots the goal mentions, as `MappingSlotsInjective` says; of the entries of a mapping inside a mapping the query says more than the theorem assumes, that their slots collide with no slot the goal mentions, since the replay computes keccak256 and a model with a collision would be no counterexample. A sum over a mapping before the call is a constant, at least the sum of the mapping's entries the goal reads for distinct address keys; after the call's writes it is that constant plus what each write to an entry of the mapping adds, the word written less the word it replaces. A model gives the caller, the value, the arguments, the ghost variables' values, the sums before the call, the storage words the goal reads (by slot, or by mapping slot and keys: one key, or more for a mapping inside a mapping) and witnesses for a `forall` in the conclusion: the counterexample to replay. If a sum is larger than the entries the model gives, entries for addresses the call does not use make up the rest (at most 16 words), so that the storage the replay builds has that sum. An entry of a mapping inside a mapping becomes the entry, for its last key, of the inner mapping, whose slot `ratsol-core` computes with keccak256; the other keys become witnesses. Nothing in the encoding is trusted: an expression it does not know becomes a free constant, so a model may be no counterexample, and the replay decides. The value of an `intN` is written by its sign, and a counterexample shows it as a signed number: `delta = -1`, not `2^256 - 1`.

`ratsol-core` gives these queries to `cvc5` (see [Verifying a contract](#verifying-a-contract)) and replays each model until the replay confirms one: each of the eleven mutants below is then `DISPROVED`, with a counterexample that shows its bug, in less than two minutes, or about four for ERC20's two.

`lake exe counterexampleReplays` replays one counterexample, written by hand, for each mutant in `ratsol-examples` that has a specification (OwnerBuggy, VaultBuggy, VaultUncheckedDeposit, TallyBuggy, TokenBuggy, RangeBuggy, ListingTruncatedPrice, ListingWrongTag, PositionBuggy, ERC20KeepsAllowance, ERC20UncheckedAllowance), and for EventsBuggy and AllowanceBuggy in this one: each is `violated` in the way the mutant is built to be, and the same call on the correct contract is not. It also reads the model `cvc5` gave for a query of the open goals of each mutant but Listing's, ERC20's, EventsBuggy and AllowanceBuggy into a call, and replays it: each is `violated` too. A few more calls check specifications with an invariant over a sum, Tally's and Token's among them: the sum computed before and after the call, an invariant a call breaks, a storage that breaks the invariant before the call (not a call the statement is about), and a storage with a slot the replay cannot name, where the sum stays unknown.

## Related repositories

- [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli): thin Rust layer (`ratsol verify`: `solc` invocation, `ratsol-core`, reports).
- [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples): example contracts, specifications, and intentionally buggy variants.
