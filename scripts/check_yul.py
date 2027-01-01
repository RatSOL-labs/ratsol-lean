#!/usr/bin/env python3
"""Check that the Yul snapshots under test/RatsolTest match solc's current output.

Usage: python3 scripts/check_yul.py <path-to-ratsol-examples> [--update]

Each example has a snapshot of `solc`'s `irOptimized` output (a `.yul` file next to its
`Code.lean`), and a theorem checked by the Lean kernel states that the Lean Yul parser reads the
snapshot as the example's Lean code. This script runs
`forge inspect <contract> irOptimized` in ratsol-examples (which pins the solc version and options)
and compares the output with the snapshot byte for byte, except that the snapshot ends with exactly
one newline (`forge inspect` prints an extra one). Exits non-zero on any difference.
With --update it writes the current output to the snapshots instead.
The snapshots in MulDiv, Sqrt and Log2 under test/RatsolTest are checked by
check_openzeppelin_yul.py, and the ones in SignedOps, Events, Emits,
Allowance and ZeroAddress by check_test_yul.py.
"""
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEST = ROOT / "test" / "RatsolTest"
CASES = [  # (forge target, snapshot)
    ("src/Owner.sol:Owner", TEST / "Owner" / "Owner.yul"),
    ("src/mutants/OwnerBuggy.sol:OwnerBuggy", TEST / "Owner" / "OwnerBuggy.yul"),
    ("src/Receiver.sol:Receiver", TEST / "Receiver" / "Receiver.yul"),
    ("src/mutants/ReceiverBuggy.sol:ReceiverBuggy", TEST / "Receiver" / "ReceiverBuggy.yul"),
    ("src/Vault.sol:Vault", TEST / "Vault" / "Vault.yul"),
    ("src/mutants/VaultBuggy.sol:VaultBuggy", TEST / "Vault" / "VaultBuggy.yul"),
    ("src/mutants/VaultUncheckedDeposit.sol:VaultUncheckedDeposit",
     TEST / "Vault" / "VaultUncheckedDeposit.yul"),
    ("src/Tally.sol:Tally", TEST / "Tally" / "Tally.yul"),
    ("src/mutants/TallyBuggy.sol:TallyBuggy", TEST / "Tally" / "TallyBuggy.yul"),
    ("src/Token.sol:Token", TEST / "Token" / "Token.yul"),
    ("src/mutants/TokenBuggy.sol:TokenBuggy", TEST / "Token" / "TokenBuggy.yul"),
    ("src/Range.sol:Range", TEST / "Range" / "Range.yul"),
    ("src/mutants/RangeBuggy.sol:RangeBuggy", TEST / "Range" / "RangeBuggy.yul"),
    ("src/Listing.sol:Listing", TEST / "Listing" / "Listing.yul"),
    ("src/mutants/ListingTruncatedPrice.sol:ListingTruncatedPrice",
     TEST / "Listing" / "ListingTruncatedPrice.yul"),
    ("src/mutants/ListingWrongTag.sol:ListingWrongTag", TEST / "Listing" / "ListingWrongTag.yul"),
    ("src/Position.sol:Position", TEST / "Position" / "Position.yul"),
    ("src/mutants/PositionBuggy.sol:PositionBuggy", TEST / "Position" / "PositionBuggy.yul"),
    ("src/ERC20.sol:ERC20", TEST / "ERC20" / "ERC20.yul"),
    ("src/mutants/ERC20KeepsAllowance.sol:ERC20KeepsAllowance",
     TEST / "ERC20" / "ERC20KeepsAllowance.yul"),
    ("src/mutants/ERC20UncheckedAllowance.sol:ERC20UncheckedAllowance",
     TEST / "ERC20" / "ERC20UncheckedAllowance.yul"),
    ("src/mutants/ERC20SilentTransferFrom.sol:ERC20SilentTransferFrom",
     TEST / "ERC20" / "ERC20SilentTransferFrom.yul"),
]


def ir_optimized(examples: pathlib.Path, target: str) -> bytes:
    out = subprocess.run(
        ["forge", "inspect", target, "irOptimized"],
        cwd=examples, check=True, capture_output=True,
    ).stdout
    return out.rstrip(b"\n") + b"\n"


def main() -> int:
    args = sys.argv[1:]
    update = "--update" in args
    args = [a for a in args if a != "--update"]
    if len(args) != 1:
        print(__doc__)
        return 2
    examples = pathlib.Path(args[0]).resolve()
    failed = False
    for target, snapshot in CASES:
        current = ir_optimized(examples, target)
        name = snapshot.relative_to(ROOT)
        if update:
            snapshot.write_bytes(current)
            print(f"WROTE {name}")
            continue
        ok = snapshot.exists() and snapshot.read_bytes() == current
        print(f"{'OK  ' if ok else 'DIFF'} {name} == irOptimized({target})")
        failed |= not ok
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
