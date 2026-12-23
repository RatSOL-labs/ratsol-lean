#!/usr/bin/env python3
"""Compile the Yul objects of the creation cases that `lake exe yulDiff objects` prints.

Usage: compile_objects.py OBJECTS_JSON OUT_JSON

For each case, the object (creation code with its runtime object nested in it) and the runtime
object alone are compiled with solc (the version pinned in foundry.toml, EVM version cancun,
optimizer off). OUT_JSON maps each case name to {"creation": HEX, "runtime": HEX} (hex digits, no 0x), the
bytecode `lake exe yulDiff OUT_JSON` runs the deployment with.

The solc binary is taken from $SOLC, or `solc` on the PATH; its version must match foundry.toml.
"""

import json
import os
import sys

from gen import check_solc, compile_yul, pinned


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
            "runtime": compile_yul(solc, evm_version, o["name"], o["runtimeYul"]),
        }
        for o in objects
    }
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)
    print(f"compiled {len(out)} objects to {out_path}")


if __name__ == "__main__":
    main()
