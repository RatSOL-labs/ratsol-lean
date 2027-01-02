# ratsol-lean

The trusted core of RatSOL, written in Lean 4.

RatSOL aims to give Solidity smart contracts, including contracts written by AI, a machine-checked proof that they meet their specification. It verifies the Yul IR that `solc` produces (via-IR pipeline), without a new programming language and without replacing `solc`.

**Website:** [ratsol.dev](https://ratsol.dev) · **Documentation:** [ratsol.dev/docs](https://ratsol.dev/docs)

> **Status:** public beta (0.x). This repository has no releases of its own: each release of [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli) is made for one commit of it, which `ratsol setup` installs, and the [release notes](https://github.com/RatSOL-labs/ratsol-cli/blob/main/CHANGELOG.md) cover both.

**To verify contracts, install [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli#installation).** This repository is for reading how the proofs work, and for working on them. To report a problem, open an issue [in `ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli/issues/new/choose), or, for a wrong `PROVED` or a security problem, follow [SECURITY.md](SECURITY.md).

## How it works

1. `ratsol-cli` compiles the contract once with `solc` and hands the output, unchanged, to `ratsol-core`, the executable of this repository.
2. A parser written in Lean reads `solc`'s Yul, and the specification becomes one Lean statement per function, about every storage, caller, value and argument.
3. Symbolic execution (`vc_meets`) proves the statements, with nothing written for the contract. The SMT solver cvc5 can close goals it leaves open; its proofs are rebuilt in Lean.
4. The Lean kernel checks the proof. If it accepts it, the result is `PROVED`. If goals stay open, `ratsol-core` asks cvc5 for a call that breaks the specification and replays it on the semantics. The result is `DISPROVED` if the replay confirms such a call, and `UNKNOWN` otherwise.

Everything that decides *what is proved* lives in Lean. The contracts of [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples) are `PROVED` this way, and each of their mutants is `DISPROVED`.

## Documentation

| Page | What it explains |
|---|---|
| [`docs/TRUSTED-BASE.md`](docs/TRUSTED-BASE.md) | What a result relies on without proof |
| [`docs/SPECIFICATIONS.md`](docs/SPECIFICATIONS.md) | The specification language, and what a specification means |
| [`docs/VERIFYING.md`](docs/VERIFYING.md) | How `ratsol-core` gets from `solc`'s output to a result: the proof, the solver, the counterexamples |
| [`docs/READING-SOLC.md`](docs/READING-SOLC.md) | The Yul parser, and the check of storage slots, selectors and event topics against `solc` |
| [`docs/DEPLOYMENT.md`](docs/DEPLOYMENT.md) | How constructors are run and proved |
| [`docs/EXAMPLES.md`](docs/EXAMPLES.md) | What is proved about each example |
| [`docs/LIBRARIES.md`](docs/LIBRARIES.md) | OpenZeppelin's `mulDiv`, `sqrt` and `log2` |
| [`docs/TESTING.md`](docs/TESTING.md) | Every check in this repository, and the test of the semantics against the EVM |
| [`docs/FILES.md`](docs/FILES.md) | What each file holds |
| [`schema/README.md`](schema/README.md) | The JSON result, field by field |
| [`test/Constructs/README.md`](test/Constructs/README.md) | The result for each Solidity construct |

## Specifications

A specification says when each public function reverts and what holds after a call that does not:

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

It can also state invariants, sums over a mapping and ghost variables. [`docs/SPECIFICATIONS.md`](docs/SPECIFICATIONS.md) describes the language.

## Building

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in `lean-toolchain`.

```bash
lake exe cache get       # first time only: downloads the Mathlib build cache
lake build               # builds the library and checks every proof in test/
```

`lake build` fails if any proof stops checking, or if a theorem marked with `#assert_proved` depends on an axiom outside the policy below. It checks several proofs at once, and some need up to about 9 GB of memory: [CONTRIBUTING.md](CONTRIBUTING.md#building) says how to build less. [`docs/TESTING.md`](docs/TESTING.md) lists the other checks. To use your build with `ratsol`, see [Installation](https://github.com/RatSOL-labs/ratsol-cli#installation) in `ratsol-cli`.

## Axiom policy

A result counts as `PROVED` only if the theorem depends on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and nothing else. Unfinished proofs (`sorry`) and native evaluation (`native_decide`, `bv_decide`), which trusts the Lean compiler, are rejected. `Ratsol/Axioms.lean` enforces this with `#assert_proved`, and `test/RatsolTest/AxiomPolicy.lean` checks that it does.

The axioms are only one part of what a result relies on. [`docs/TRUSTED-BASE.md`](docs/TRUSTED-BASE.md) lists all of it: the semantics, the parser, the kernel, keccak256, and `solc`'s step from Yul to bytecode.

## Layout

| Path | Purpose |
|---|---|
| `Ratsol/Yul/` | The Yul parser, and running Yul on the semantics |
| `Ratsol/Abi/`, `Ratsol/Layout/` | Solidity's ABI encoding, selectors and storage layout |
| `Ratsol/Solc/` | Reading `solc`'s standard JSON output, and comparing it with Lean's layout and selectors |
| `Ratsol/Spec/` | The specification language and its translation into Lean statements |
| `Ratsol/Ghost/` | Sums over a mapping |
| `Ratsol/VC/`, `Ratsol/Tactic/` | Symbolic execution and the other proof automation |
| `Ratsol/Math/` | Facts about numbers behind `mulDiv`, `sqrt`, `log2` and signed arithmetic |
| `Ratsol/Replay/` | Replaying a counterexample on the semantics |
| `Ratsol/Verify/` | `ratsol-core` |
| `SolcVersions.lean`, `solc-versions.json` | The supported releases of `solc` |
| `schema/` | The JSON result that `ratsol-cli` reads |
| `test/`, `difftest/`, `scripts/` | Tests and checks |

The Yul and EVM semantics is [RatSOL-labs/EVMYulLean](https://github.com/RatSOL-labs/EVMYulLean), a fork of Nethermind's [EVMYulLean](https://github.com/NethermindEth/EVMYulLean), pinned by tag in `lakefile.lean`.

## Related repositories

- [`ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli): the `ratsol` command.
- [`ratsol-examples`](https://github.com/RatSOL-labs/ratsol-examples): example contracts, specifications, and intentionally buggy variants.

## Contributing

Fixes for open issues are welcome: see [CONTRIBUTING.md](CONTRIBUTING.md). Report a wrong `PROVED` or a security problem privately, as [SECURITY.md](SECURITY.md) says.

## License

[Apache License 2.0](LICENSE).
