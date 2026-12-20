#!/usr/bin/env python3
"""Check that the Yul embedded in the example harnesses under test/RatsolTest matches solc's output.

Usage: python3 scripts/check_yul.py <path-to-ratsol-examples>

Runs `forge inspect <contract> irOptimized` in ratsol-examples (which pins the solc version and
options), takes the runtime object's code block, applies the documented manual edits (strip
comments, replace `memoryguard(0x80)` by `0x80`), and compares it token by token with the Lean
definition. Exits non-zero on any difference.
"""
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEST = ROOT / "test" / "RatsolTest"
CASES = [  # (forge target, runtime object name pattern, Lean file, Lean definition)
    ("src/Owner.sol:Owner", r'object "Owner_\d+_deployed"', TEST / "Owner" / "Code.lean", "ownerCode"),
    ("src/mutants/OwnerBuggy.sol:OwnerBuggy", r'object "OwnerBuggy_\d+_deployed"',
     TEST / "Owner" / "Code.lean", "ownerBuggyCode"),
    ("src/Receiver.sol:Receiver", r'object "Receiver_\d+_deployed"',
     TEST / "Receiver" / "Code.lean", "receiverCode"),
    ("src/mutants/ReceiverBuggy.sol:ReceiverBuggy", r'object "ReceiverBuggy_\d+_deployed"',
     TEST / "Receiver" / "Code.lean", "receiverBuggyCode"),
    ("src/Vault.sol:Vault", r'object "Vault_\d+_deployed"', TEST / "Vault" / "Code.lean", "vaultCode"),
    ("src/mutants/VaultBuggy.sol:VaultBuggy", r'object "VaultBuggy_\d+_deployed"',
     TEST / "Vault" / "Code.lean", "vaultBuggyCode"),
]


def block(text: str, start: int) -> str:
    """Return the balanced {...} block that opens at or after `start`."""
    i = text.index("{", start)
    depth = 0
    for j in range(i, len(text)):
        if text[j] == "{":
            depth += 1
        elif text[j] == "}":
            depth -= 1
            if depth == 0:
                return text[i : j + 1]
    raise ValueError("unbalanced braces")


def tokens(text: str) -> list[str]:
    return re.findall(r"[A-Za-z_][A-Za-z0-9_]*|0x[0-9a-fA-F]+|\d+|:=|\S", text)


def solc_runtime(examples: pathlib.Path, target: str, obj: str) -> list[str]:
    out = subprocess.run(
        ["forge", "inspect", target, "irOptimized"],
        cwd=examples, check=True, capture_output=True, text=True,
    ).stdout
    out = re.sub(r"/\*\*.*?\*/", "", out, flags=re.S)
    out = re.sub(r"///[^\n]*", "", out)
    runtime = out[re.search(obj, out).start():]
    code = block(runtime, runtime.index("code"))
    inner = block(code, 1)  # solc wraps the code in an extra block
    return tokens(inner.replace("memoryguard(0x80)", "0x80"))


def lean_dispatcher(lean_file: pathlib.Path, name: str) -> list[str]:
    text = lean_file.read_text()
    d = text[text.index(f"def {name}"):]
    return tokens(block(d, d.index("<s")))


def main() -> int:
    if len(sys.argv) != 2:
        print(__doc__)
        return 2
    examples = pathlib.Path(sys.argv[1]).resolve()
    failed = False
    for target, obj, lean_file, name in CASES:
        ok = solc_runtime(examples, target, obj) == lean_dispatcher(lean_file, name)
        print(f"{'OK  ' if ok else 'DIFF'} {name} == irOptimized({target})")
        failed |= not ok
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
