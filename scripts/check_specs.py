#!/usr/bin/env python3
"""Check that the specification snapshots under test/RatsolTest match ratsol-examples.

Usage: python3 scripts/check_specs.py <path-to-ratsol-examples> [--update]

The specifications are written in ratsol-examples (`spec/<Contract>.spec`). Each example here has a
snapshot of its specification (`test/RatsolTest/<Contract>/<Contract>.spec`), and a theorem checked
by the Lean kernel states that the contract's Yul code meets the snapshot. This script compares each
snapshot with the file in ratsol-examples byte for byte, then runs `lake exe specCheck` on the
snapshots and checks that every one is a valid specification and that the hash Lean computes for it
is the SHA-256 that Python's hashlib computes. Exits non-zero on any difference.
With --update it copies the files from ratsol-examples to the snapshots instead.
"""
import hashlib
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEST = ROOT / "test" / "RatsolTest"
CONTRACTS = ["Owner", "Vault", "Tally", "Token", "Range", "Listing", "Position", "ERC20"]
LINE = re.compile(r"^OK   (\S+) \w+: \d+ functions, sha256 ([0-9a-f]{64})$")


def lean_hashes() -> dict[str, str] | None:
    """The hash `lake exe specCheck` prints for each snapshot, or None if a snapshot fails."""
    run = subprocess.run(["lake", "exe", "specCheck"], cwd=ROOT, capture_output=True, text=True)
    hashes = {}
    for line in run.stdout.splitlines():
        if m := LINE.match(line):
            hashes[m.group(1)] = m.group(2)
        elif line.startswith("FAIL"):
            print(line)
    if run.returncode != 0:
        print(run.stderr.strip())
        return None
    return hashes


def main() -> int:
    args = sys.argv[1:]
    update = "--update" in args
    args = [a for a in args if a != "--update"]
    if len(args) != 1:
        print(__doc__)
        return 2
    examples = pathlib.Path(args[0]).resolve()
    failed = False
    for name in CONTRACTS:
        source = examples / "spec" / f"{name}.spec"
        snapshot = TEST / name / f"{name}.spec"
        rel = snapshot.relative_to(ROOT)
        if update:
            if not source.exists():
                print(f"MISSING {source}")
                failed = True
                continue
            snapshot.write_bytes(source.read_bytes())
            print(f"WROTE {rel}")
            continue
        ok = source.exists() and snapshot.exists() and snapshot.read_bytes() == source.read_bytes()
        print(f"{'OK  ' if ok else 'DIFF'} {rel} == spec/{name}.spec")
        failed |= not ok
    if update:
        return 1 if failed else 0
    hashes = lean_hashes()
    if hashes is None:
        print("FAIL lake exe specCheck")
        return 1
    for name in CONTRACTS:
        rel = str((TEST / name / f"{name}.spec").relative_to(ROOT))
        expected = hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()
        ok = hashes.get(rel) == expected
        print(f"{'OK  ' if ok else 'DIFF'} {rel}: Lean sha256 {hashes.get(rel)} == hashlib")
        failed |= not ok
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
