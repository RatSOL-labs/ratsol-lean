import Lake
open Lake DSL

package «ratsol-lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]
  -- Mathlib is marked for the module system and these files are not modules yet; without this,
  -- Lake warns once per Mathlib import in every module and the build traces grow very large.
  allowNonModules := true

-- cvc5's library for lean-smt: RatSOL-labs' fork of lean-cvc5 (Apache-2.0), whose build checks the SHA-256
-- of each archive it downloads. Required here so that Lake takes it instead of the one lean-smt names.
require cvc5 from git "https://github.com/RatSOL-labs/lean-cvc5" @ "ratsol-v0.1"

-- SMT solver whose proofs are rebuilt in Lean (lean-smt, with cvc5 through lean-cvc5). It comes
-- before the semantics: Lake takes the version of a package both require (Mathlib) from the later
-- requirement, the semantics'.
require smt from git "https://github.com/ufmg-smite/lean-smt" @ "412049cbdcb2c2c099462254dcecb7b7ae20d55e"

-- Pinned Yul/EVM semantics: RatSOL-labs fork of Nethermind's EVMYulLean (Apache-2.0).
-- `ratsol-v0.8` = upstream 047f630 + kernel-provable zero padding + switch runs only the matching case
-- + port to Lean and Mathlib v4.37.1 + a block stops at break, continue and leave + a switch without
-- default gets an empty default + more builtins in the Yul notation + revert keeps its revert data
-- + Yul codesize, codecopy, datasize, dataoffset and datacopy read the code's bytes and data objects
-- + Yul setimmutable and loadimmutable + the C code of SHA-256 and keccak256 is in the fork.
require evmyul from git "https://github.com/RatSOL-labs/EVMYulLean" @ "ratsol-v0.8"

@[default_target]
lean_lib Ratsol

-- The `solc` releases `ratsol verify` supports, with the hashes of their binaries. Lean reads the file
-- with `include_str`, which Lake does not see.
input_file solcVersions where
  path := "solc-versions.json"
  text := true

-- The module that reads it, outside `Ratsol` so that a new release does not rebuild the whole library.
lean_lib SolcVersions where
  needs := #[solcVersions]

-- The solver `vc_meets` can close open goals with (lean-smt and cvc5), outside `Ratsol`: importing
-- it costs every module that imports `Ratsol`, and an executable cannot link it next to Lean's
-- runtime (both carry CaDiCaL). Lean files that use it import it, and `lean` loads cvc5's library.
@[default_target]
lean_lib RatsolSolver where
  roots := #[`Ratsol.VC.Solver]

-- Snapshots of `solc`'s Yul output that tests read with `include_str`. Lake does not see such
-- reads, so the test library depends on the snapshots explicitly: changing one rebuilds the tests.
input_dir yulSnapshots where
  path := "test/RatsolTest"
  text := true
  filter := .extension "yul"

-- Snapshots of `solc`'s standard JSON output, read the same way for the bytecode.
input_dir jsonSnapshots where
  path := "test/RatsolTest"
  text := true
  filter := .extension "json"

-- Snapshots of the specifications in ratsol-examples, read the same way.
input_dir specSnapshots where
  path := "test/RatsolTest"
  text := true
  filter := .extension "spec"

-- Tests are proofs: `lake build` fails if any of them stops checking.
@[default_target]
lean_lib RatsolTest where
  srcDir := "test"
  needs := #[yulSnapshots, jsonSnapshots, specSnapshots]

-- Concrete scenarios for the Owner example, compared with the EVM in ratsol-examples.
lean_exe ownerScenarios where
  root := `RatsolTest.Owner.Scenarios
  srcDir := "test"

-- Concrete scenarios for the Receiver example, compared with the EVM in ratsol-examples.
lean_exe receiverScenarios where
  root := `RatsolTest.Receiver.Scenarios
  srcDir := "test"

-- Concrete scenarios for the Vault example, compared with the EVM in ratsol-examples.
lean_exe vaultScenarios where
  root := `RatsolTest.Vault.Scenarios
  srcDir := "test"

-- Concrete scenarios for the Tally example, compared with the EVM in ratsol-examples.
lean_exe tallyScenarios where
  root := `RatsolTest.Tally.Scenarios
  srcDir := "test"

-- Concrete scenarios for the Token example, compared with the EVM in ratsol-examples.
lean_exe tokenScenarios where
  root := `RatsolTest.Token.Scenarios
  srcDir := "test"

-- Concrete scenarios for the Range example, compared with the EVM in ratsol-examples.
lean_exe rangeScenarios where
  root := `RatsolTest.Range.Scenarios
  srcDir := "test"

-- Concrete scenarios for the Listing example, compared with the EVM in ratsol-examples.
lean_exe listingScenarios where
  root := `RatsolTest.Listing.Scenarios
  srcDir := "test"

-- Differential test: runs Yul programs on the semantics and prints the outcomes as JSON for
-- `difftest/`, which replays them on the EVM.
lean_exe yulDiff where
  root := `RatsolTest.Diff.Main
  srcDir := "test"

-- Cross-check with solc: the storage layout and selectors Lean computes, and the constants the
-- proofs use, against the snapshots of solc's standard JSON output.
lean_exe crossCheck where
  root := `RatsolTest.Solc.Main
  srcDir := "test"

-- Specifications: checks each example's `.spec` against its interface and prints its hash.
lean_exe specCheck where
  root := `RatsolTest.Spec.Main
  srcDir := "test"

-- Counterexamples replayed on the semantics: each mutant violates its specification on a call written
-- by hand, and the correct contract does not.
lean_exe counterexampleReplays where
  root := `RatsolTest.Replay.Main
  srcDir := "test"

-- Forged proofs: files that a program inside the process that checks a proof could leave behind, none of
-- which `ratsol-core` may accept.
lean_exe recheckForgeries where
  root := `RatsolTest.Verify.Forgeries
  srcDir := "test"
  needs := #[RatsolSolver]

-- The Lean side of `ratsol verify` (ratsol-cli): reads solc's output and a specification, asks Lean
-- to check the theorem that the contract's Yul meets it, and writes the result as JSON.
lean_exe «ratsol-core» where
  root := `Ratsol.Verify.Main
  -- the Lean file it writes imports the solver
  needs := #[RatsolSolver]
