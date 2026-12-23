#!/usr/bin/env python3
"""Check that the solc output snapshots under test/RatsolTest match solc's current output.

Usage: python3 scripts/check_solc_json.py <path-to-ratsol-examples> [--update]

Next to each Yul snapshot (`X.yul`, see check_yul.py) is `X.json`: the output of
`solc --standard-json` for the example's source, with the AST, `storageLayout`,
`evm.methodIdentifiers` and the creation and runtime bytecode (`evm.bytecode.object`,
`evm.deployedBytecode.object`). `lake exe crossCheck` reads these snapshots and compares the storage
layout and selectors Lean computes from the AST with the ones solc reported; the deployment
scenarios run the creation code on the bytecode.

This script rebuilds each snapshot and compares it with the file byte for byte. The compiler input
is `forge inspect <contract> standardJson` in ratsol-examples, so the sources and settings (version,
optimizer, evmVersion, viaIR) are the ones foundry.toml pins; only the requested outputs change.
It also compiles the same input for `irOptimized` and checks that it is the Yul snapshot `X.yul`
byte for byte, so the two snapshots describe one compilation.
solc is the `solc` on PATH, which must be the version foundry.toml pins (with solc-select, the script
sets SOLC_VERSION to it). Exits non-zero on any difference. With --update it writes the current output
to the snapshots instead.
"""
import json
import os
import pathlib
import re
import subprocess
import sys

from check_yul import CASES, ROOT

OUTPUTS = {"*": {"": ["ast"], "*": [
    "storageLayout", "evm.methodIdentifiers", "evm.bytecode.object", "evm.deployedBytecode.object",
]}}


def pinned_version(examples: pathlib.Path) -> str:
    text = (examples / "foundry.toml").read_text()
    match = re.search(r'^solc_version\s*=\s*"([^"]+)"', text, re.MULTILINE)
    if not match:
        raise SystemExit("foundry.toml does not pin solc_version")
    return match.group(1)


def solc_env(version: str) -> dict:
    env = dict(os.environ, SOLC_VERSION=version)
    out = subprocess.run(["solc", "--version"], env=env, check=True, capture_output=True, text=True)
    if f"Version: {version}+" not in out.stdout:
        raise SystemExit(f"solc on PATH is not {version}:\n{out.stdout}")
    return env


def compile_input(examples: pathlib.Path, target: str) -> dict:
    return json.loads(subprocess.run(
        ["forge", "inspect", target, "standardJson"],
        cwd=examples, check=True, capture_output=True,
    ).stdout)


def solc(compiler_input: dict, outputs: dict, target: str, env: dict) -> bytes:
    compiler_input = dict(compiler_input, settings=dict(compiler_input["settings"], outputSelection=outputs))
    out = subprocess.run(
        ["solc", "--standard-json"], input=json.dumps(compiler_input).encode(),
        env=env, check=True, capture_output=True,
    ).stdout
    errors = [e for e in json.loads(out).get("errors", []) if e.get("severity") == "error"]
    if errors:
        raise SystemExit(f"solc failed on {target}:\n" + "\n".join(e["formattedMessage"] for e in errors))
    return out


def ir_optimized(compiler_input: dict, target: str, env: dict) -> bytes:
    source, name = target.split(":")
    out = json.loads(solc(compiler_input, {"*": {"*": ["irOptimized"]}}, target, env))
    return out["contracts"][source][name]["irOptimized"].rstrip("\n").encode() + b"\n"


def main() -> int:
    args = sys.argv[1:]
    update = "--update" in args
    args = [a for a in args if a != "--update"]
    if len(args) != 1:
        print(__doc__)
        return 2
    examples = pathlib.Path(args[0]).resolve()
    env = solc_env(pinned_version(examples))
    failed = False
    for target, yul in CASES:
        snapshot = yul.with_suffix(".json")
        compiler_input = compile_input(examples, target)
        current = solc(compiler_input, OUTPUTS, target, env).rstrip(b"\n") + b"\n"
        name = snapshot.relative_to(ROOT)
        same_yul = yul.exists() and yul.read_bytes() == ir_optimized(compiler_input, target, env)
        if not same_yul:
            print(f"DIFF {yul.relative_to(ROOT)} == irOptimized of the same compilation ({target})")
            failed = True
        if update:
            snapshot.write_bytes(current)
            print(f"WROTE {name}")
            continue
        ok = snapshot.exists() and snapshot.read_bytes() == current
        print(f"{'OK  ' if ok else 'DIFF'} {name} == solc --standard-json ({target})")
        failed |= not ok
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
