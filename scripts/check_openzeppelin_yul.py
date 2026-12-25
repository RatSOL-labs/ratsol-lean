#!/usr/bin/env python3
"""Check that the Yul snapshots of contracts that use OpenZeppelin match solc's current output.

Usage: python3 scripts/check_openzeppelin_yul.py <path-to-openzeppelin-contracts> [--update]

The contracts in test/RatsolTest/MulDiv and test/RatsolTest/Sqrt use OpenZeppelin's `Math`, which
is not part of this repository: the argument is a checkout of openzeppelin-contracts at the version
pinned below. Each `X.sol` there is compiled with the settings ratsol-examples pins (via-IR, optimizer with 200 runs,
evmVersion cancun), and its `irOptimized` output, without source location comments, is compared with
`X.yul` byte for byte. solc is the `solc` on PATH, which must be 0.8.39 (with solc-select, the
script sets SOLC_VERSION to it). Exits non-zero on any difference.
With --update it writes the current output to the snapshots instead.
"""
import json
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DIRECTORIES = [ROOT / "test" / "RatsolTest" / name for name in ("MulDiv", "Sqrt")]
SOLC_VERSION = "0.8.39"
OPENZEPPELIN_VERSION = "5.7.0"
IMPORTS = ["utils/Panic.sol", "utils/math/Math.sol", "utils/math/SafeCast.sol"]


def run_solc(args: list[str], text: str | None = None) -> str:
    env = {**os.environ, "SOLC_VERSION": SOLC_VERSION}
    return subprocess.run(
        ["solc", *args], input=text, env=env, check=True, capture_output=True, text=True,
    ).stdout


def ir_optimized(openzeppelin: pathlib.Path, source: pathlib.Path) -> bytes:
    sources = {source.name: {"content": source.read_text()}}
    for path in IMPORTS:
        text = (openzeppelin / "contracts" / path).read_text()
        sources[f"@openzeppelin/contracts/{path}"] = {"content": text}
    settings = {
        "viaIR": True,
        "optimizer": {"enabled": True, "runs": 200},
        "evmVersion": "cancun",
        "debug": {"debugInfo": []},
        "outputSelection": {source.name: {source.stem: ["irOptimized"]}},
    }
    request = {"language": "Solidity", "sources": sources, "settings": settings}
    output = json.loads(run_solc(["--standard-json"], json.dumps(request)))
    errors = [e["formattedMessage"] for e in output.get("errors", []) if e["severity"] == "error"]
    if errors:
        raise SystemExit("\n".join(errors))
    text = output["contracts"][source.name][source.stem]["irOptimized"]
    return text.encode().rstrip(b"\n") + b"\n"


def main() -> int:
    args = sys.argv[1:]
    update = "--update" in args
    args = [a for a in args if a != "--update"]
    if len(args) != 1:
        print(__doc__)
        return 2
    openzeppelin = pathlib.Path(args[0]).resolve()
    version = json.loads((openzeppelin / "contracts" / "package.json").read_text())["version"]
    if version != OPENZEPPELIN_VERSION:
        raise SystemExit(f"expected OpenZeppelin Contracts {OPENZEPPELIN_VERSION}, found {version}")
    if f"Version: {SOLC_VERSION}+" not in run_solc(["--version"]):
        raise SystemExit(f"solc on PATH is not {SOLC_VERSION}")
    failed = False
    for source in sorted(p for directory in DIRECTORIES for p in directory.glob("*.sol")):
        snapshot = source.with_suffix(".yul")
        current = ir_optimized(openzeppelin, source)
        name = snapshot.relative_to(ROOT)
        if update:
            snapshot.write_bytes(current)
            print(f"WROTE {name}")
            continue
        ok = snapshot.exists() and snapshot.read_bytes() == current
        print(f"{'OK  ' if ok else 'DIFF'} {name}")
        failed |= not ok
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
