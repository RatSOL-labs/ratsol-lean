#!/usr/bin/env python3
"""Check that the Yul snapshots of the contracts kept in this repository match solc's current output.

Usage: python3 scripts/check_test_yul.py [--update]

Each contract in SOURCES is compiled with the settings ratsol-examples pins (via-IR, optimizer with
200 runs, evmVersion cancun), and its `irOptimized` output, without source location comments, is
compared with the `.yul` file next to it byte for byte. solc is the `solc` on PATH, which must be 0.8.39 (with solc-select, the
script sets SOLC_VERSION to it). Exits non-zero on any difference.
With --update it writes the current output to the snapshots instead.
"""
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEST = ROOT / "test" / "RatsolTest"
SOURCES = [
    TEST / "SignedOps" / "SignedOps.sol",
    TEST / "Events" / "Events.sol",
    TEST / "Events" / "EventsBuggy.sol",
    TEST / "Emits" / "Emits.sol",
    TEST / "Emits" / "EmitsBuggy.sol",
    TEST / "Allowance" / "Allowance.sol",
    TEST / "Allowance" / "AllowanceBuggy.sol",
    TEST / "ZeroAddress" / "ZeroAddress.sol",
    TEST / "ZeroAddress" / "ZeroAddressBuggy.sol",
]
SOLC_VERSION = "0.8.39"


def run_solc(args: list[str], text: str | None = None) -> str:
    env = {**os.environ, "SOLC_VERSION": SOLC_VERSION}
    return subprocess.run(
        ["solc", *args], input=text, env=env, check=True, capture_output=True, text=True,
    ).stdout


def ir_optimized(source: pathlib.Path) -> bytes:
    settings = {
        "viaIR": True,
        "optimizer": {"enabled": True, "runs": 200},
        "evmVersion": "cancun",
        "debug": {"debugInfo": []},
        "outputSelection": {source.name: {source.stem: ["irOptimized"]}},
    }
    sources = {source.name: {"content": source.read_text()}}
    request = {"language": "Solidity", "sources": sources, "settings": settings}
    output = json.loads(run_solc(["--standard-json"], json.dumps(request)))
    errors = [e["formattedMessage"] for e in output.get("errors", []) if e["severity"] == "error"]
    if errors:
        raise SystemExit("\n".join(errors))
    text = output["contracts"][source.name][source.stem]["irOptimized"]
    return text.encode().rstrip(b"\n") + b"\n"


def main() -> int:
    args = sys.argv[1:]
    if args not in ([], ["--update"]):
        print(__doc__)
        return 2
    if f"Version: {SOLC_VERSION}+" not in run_solc(["--version"]):
        raise SystemExit(f"solc on PATH is not {SOLC_VERSION}")
    failed = False
    for source in SOURCES:
        snapshot = source.with_suffix(".yul")
        current = ir_optimized(source)
        name = snapshot.relative_to(ROOT)
        if args:
            snapshot.write_bytes(current)
            print(f"WROTE {name}")
            continue
        ok = snapshot.exists() and snapshot.read_bytes() == current
        print(f"{'OK  ' if ok else 'DIFF'} {name}")
        failed = failed or not ok
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
