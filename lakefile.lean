import Lake
open Lake DSL

package «ratsol-lean» where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Pinned Yul/EVM semantics: RatSOL-labs fork of Nethermind's EVMYulLean (Apache-2.0).
-- `ratsol-v0.2` = upstream 047f630 + kernel-provable zero padding + switch runs only the matching case.
require evmyul from git "https://github.com/RatSOL-labs/EVMYulLean" @ "ratsol-v0.2"

@[default_target]
lean_lib Ratsol

-- Tests are proofs: `lake build` fails if any of them stops checking.
@[default_target]
lean_lib RatsolTest where
  srcDir := "test"

-- Concrete scenarios for the Owner example, compared with the EVM in ratsol-examples.
lean_exe ownerScenarios where
  root := `RatsolTest.Owner.Scenarios
  srcDir := "test"
