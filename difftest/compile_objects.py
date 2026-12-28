#!/usr/bin/env python3
"""Compile the Yul objects of the creation cases that `lake exe yulDiff objects` prints.

Usage: compile_objects.py OBJECTS_JSON OUT_JSON

For each case, the object (creation code with its runtime object nested in it) and the runtime
object alone (with `loadimmutable` in it, which solc does not compile alone, the runtime object as solc
reports it for the whole object) are compiled with solc (the version pinned in foundry.toml, EVM version cancun,
optimizer off). OUT_JSON maps each case name to {"creation": HEX, "runtime": HEX} (hex digits, no 0x), the
bytecode `lake exe yulDiff OUT_JSON` runs the deployment with.

The solc binary is taken from $SOLC, or `solc` on the PATH; its version must match foundry.toml.
"""

import json
import os
import subprocess
import sys

from gen import check_solc, compile_yul, pinned


def runtime_bytecode(solc, evm_version, o):
    if "loadimmutable" not in o["runtimeYul"]:
        return compile_yul(solc, evm_version, o["name"], o["runtimeYul"])
    request = {
        "language": "Yul",
        "sources": {"case.yul": {"content": o["yul"]}},
        "settings": {
            "evmVersion": evm_version,
            "outputSelection": {"*": {"*": ["evm.deployedBytecode.object"]}},
        },
    }
    proc = subprocess.run(
        [solc, "--standard-json"], input=json.dumps(request), capture_output=True, text=True, check=True
    )
    output = json.loads(proc.stdout)
    if output.get("errors"):
        sys.exit(f"solc rejected case {o['name']}:\n{output['errors']}")
    (contract,) = output["contracts"]["case.yul"].values()
    return contract["evm"]["deployedBytecode"]["object"]


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    objects_path, out_path = sys.argv[1:]
    solc = os.environ.get("SOLC", "solc")
    check_solc(solc, pinned("solc_version"))
    evm_version = pinned("evm_version")
    with open(objects_path) as f:
        objects = json.load(f)
    out = {
        o["name"]: {
            "creation": compile_yul(solc, evm_version, o["name"], o["yul"]),
            "runtime": runtime_bytecode(solc, evm_version, o),
        }
        for o in objects
    }
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)
    print(f"compiled {len(out)} objects to {out_path}")


if __name__ == "__main__":
    main()
