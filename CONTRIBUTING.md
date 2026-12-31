# Contributing to ratsol-lean

Contributions to RatSOL fix problems. **Read the [contribution guide](https://github.com/RatSOL-labs/ratsol-cli/blob/main/CONTRIBUTING.md) first**: it says which issues you can take, what a pull request needs, and how the review goes. The issues of this repository are [in `ratsol-cli`](https://github.com/RatSOL-labs/ratsol-cli/issues). Report a wrong `PROVED` or a security problem [privately](SECURITY.md).

This page has only what is different here.

## Before you start

This is the core that decides what is `PROVED` and `DISPROVED`, so almost every change here is one of the [fixes that can change a result](https://github.com/RatSOL-labs/ratsol-cli/blob/main/CONTRIBUTING.md#fixes-that-can-change-a-result), and needs what that section asks for.

[`docs/VERIFYING.md`](docs/VERIFYING.md) explains how a result comes about, [`docs/FILES.md`](docs/FILES.md) what each file holds, and [`docs/TRUSTED-BASE.md`](docs/TRUSTED-BASE.md) what a result relies on.

## Building

```bash
lake exe cache get
lake build Ratsol RatsolSolver ratsol-core
```

You need [elan](https://github.com/leanprover/elan), several gigabytes of disk and time for the first build.

**Do not start with a plain `lake build`.** It also checks every proof in `test/`, several at once. Most of them need up to 4 GB of memory each, and a few need up to about 9 GB. Build the ones your change touches instead, one at a time:

```bash
lake build RatsolTest.Owner.VC
```

## Testing

- Add a test that fails without the fix: a proof or a check in `test/RatsolTest/`, or a contract in [`test/Constructs/`](test/Constructs/README.md) with its row in the table.
- Run the checks of [`docs/TESTING.md`](docs/TESTING.md) that your change can affect. For a contract in `test/Constructs/`, which needs `ratsol`, `solc` 0.8.39 and `cvc5`:

  ```bash
  python3 scripts/check_constructs.py ForLoop
  ```

- To try your build with `ratsol`, set `RATSOL_LEAN_DIR` to your checkout.
- List in the pull request what you ran. You do not have to run everything: the maintainer runs the full test before the merge.

## Rules

- No new axiom, and no `sorry`, `native_decide` or `bv_decide`: see the [axiom policy](README.md#axiom-policy).
- Do not weaken a check, a theorem or a test to make something pass. If the test itself is wrong, explain why.
- Do not change the versions of Lean, Mathlib, `solc`, `cvc5` or EVMYulLean.
- If a result relies on something new, add it to `docs/TRUSTED-BASE.md`.
- Commands, files and results that users see are described in `ratsol-cli`. If your fix changes one, say so, so that its release notes can name it.
