#!/usr/bin/env bash
# Differential test: run every case on EVMYulLean (lake exe yulDiff), then on the EVM (forge test).
# Run from anywhere; requires Lean (elan), Foundry, and solc at the version pinned in foundry.toml.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out generated
(cd .. && lake exe yulDiff) > out/cases.json
python3 gen.py out/cases.json generated/Diff.t.sol
forge test "$@"
