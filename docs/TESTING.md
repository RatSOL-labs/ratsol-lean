# Testing

Every command runs from the root of the repository.

## Commands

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
python3 scripts/check_solc_versions.py ../ratsol-examples  # checks the results of the examples with the oldest `solc`, the first one for cancun and the latest (needs ratsol-cli and cvc5; several hours)
lake exe crossCheck         # compares Lean's storage layout, selectors and event topics with the solc JSON snapshots
lake exe specCheck          # checks each example's specification and prints its SHA-256
python3 scripts/check_specs.py ../ratsol-examples  # checks the specification snapshots and their hashes
lake exe recheckForgeries   # checks that `ratsol-core` accepts none of several forged proofs
lake exe counterexampleReplays  # replays a counterexample for each mutant (see VERIFYING.md)
lake exe ratsol-core verify ...  # verifies a contract (see VERIFYING.md; ratsol-cli runs it)
lake exe ratsol-core spec-new ...  # writes a skeleton specification (see SPECIFICATIONS.md; ratsol-cli runs it)
```

## The solver's library

The SMT solver that `vc_meets` can close open goals with (see [Closing open goals with an SMT solver](VERIFYING.md#closing-open-goals-with-an-smt-solver)) comes from [lean-smt](https://github.com/ufmg-smite/lean-smt) and [lean-cvc5](https://github.com/RatSOL-labs/lean-cvc5), pinned in `lake-manifest.json`. `lakefile.lean` requires RatSOL-labs' fork of lean-cvc5 itself, so that Lake takes it instead of the one lean-smt names. The fork only changes the build: it has the SHA-256 of each archive it downloads, and stops if a file is another one. Building it downloads a static build of cvc5 and links it into a library that Lake loads for the modules that use the solver; `lean` run by hand on such a file needs `--load-dynlib=.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.dylib` (`.so` on Linux). `smt` is required before `evmyul` in `lakefile.lean` so that the semantics' Mathlib version is the one used.

## Testing the semantics

Every proof here is only as good as the Yul semantics it runs on, so the semantics is tested against the EVM.

**Differential test.** `difftest/run.sh` runs 55 small Yul programs and 13 deployments of creation code on both sides and compares status, return data (or revert data, or the deployed code) and storage:

1. `lake exe yulDiff` runs each program (`test/RatsolTest/Diff/`) on EVMYulLean and prints, as JSON, the program's source text, the transaction and the outcome. The programs are written with `<yul ... >`, which keeps the exact text the AST was elaborated from, so a mistake in the translation from text to AST is caught too.
2. `difftest/gen.py` compiles each text with the pinned `solc` (strict assembly, `cancun`, no optimizer) and writes one Foundry test per program.
3. `forge test` runs the bytecode on the EVM with the same storage, caller, value and calldata, and fails on any difference. Storage slots the EVM writes, or that were set before the call, must hold 0 unless EVMYulLean lists them. A revert's data is compared too.

Creation code reads its own bytes, so the Lean side of a deployment needs the bytecode `solc` assembles. Each creation case (`test/RatsolTest/Diff/Creation.lean`) is a Yul object `C` with a nested object `C_deployed`, as `solc` writes them. `lake exe yulDiff objects` prints the objects, `difftest/compile_objects.py` compiles each object and its nested object alone (`solc` does not compile an object alone if it reads an immutable: then it takes the runtime bytecode `solc` reports for the whole object), and `lake exe yulDiff` runs the deployment with that bytecode followed by the constructor arguments (data objects from `creationObjects`). The Foundry test deploys the same bytecode with `create`, from the same caller with the same value, and compares the deployed code (`EXTCODECOPY` of the new contract against what the creation code returned in Lean), the new contract's storage and any revert data. A case may also call the new contract: Lean runs the runtime code with the storage and the immutables the deployment left, and the outcome of the call is compared instead of the code. The cases cover what `solc`'s constructors do: reading a constructor argument from the end of the code (and reverting when it is too short), `codesize`, `datasize`, `dataoffset` and `codecopy` past the end of the code, returning the runtime object or a part of it, `callvalue`, a revert with data, and `stop` (no code deployed).

The programs cover the patterns in `solc`'s output: `switch` with and without `default` (also inside loops), `for` with `break` and `continue`, `leave`, functions with several return values, recursion, right-to-left argument evaluation, arithmetic and bit operations at their edge cases, `solc`'s reads and writes of packed fields, memory, `mcopy` and `calldatacopy` (overlapping, and past the end of their source), calldata, storage, transient storage, `keccak256`, the call environment, revert data (with `solc`'s `Panic` and `Error(string)` layouts), and `invalid`.

On the fork at `ratsol-v0.3`, 8 of the 43 programs the test had then disagreed with the EVM. They exposed three bugs, all fixed in the fork: statements after `break`, `continue` or `leave` still ran (and a later `sstore` failed with `StaticModeViolation`), the `<s ... >` notation gave a `switch` without `default` the default `{ break }`, and the notation did not know `stop`, `mstore8`, `tload`, `tstore` and other builtins. The fork's `docs/INTERPRETER-REVIEW.md` describes them and the rest of a review of the interpreter. Until `ratsol-v0.5`, Yul `revert` also dropped its revert data, so the test could not compare it; the fork now keeps it, and five programs revert with non-empty data.

**Receiver example.** `solc` places `receive` and `fallback` after the selector `switch`, which has no `default`: exactly the path of those bugs. `lake exe receiverScenarios` runs the same eight scenarios as the Foundry tests in `ratsol-examples`; on `ratsol-v0.3` only 2 of them passed.
