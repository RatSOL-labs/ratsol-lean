#!/usr/bin/env bash
# Differential test: run every case on EVMYulLean (lake exe yulDiff), then on the EVM (forge test).
# Creation cases need solc's bytecode on the Lean side too, so their Yul objects are compiled first.
# Run from anywhere; requires Lean (elan), Foundry, and solc at the version pinned in foundry.toml.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out generated
(cd .. && lake exe yulDiff objects) > out/objects.json
python3 compile_objects.py out/objects.json out/compiled.json
(cd .. && lake exe yulDiff difftest/out/compiled.json) > out/cases.json
python3 gen.py out/cases.json generated/Diff.t.sol
forge test "$@"
