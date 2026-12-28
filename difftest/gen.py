#!/usr/bin/env python3
"""Turn the output of `lake exe yulDiff` into Foundry tests.

Usage: gen.py CASES_JSON OUT_SOL

Each case's Yul text is compiled with solc (the version pinned in foundry.toml, EVM version cancun,
optimizer off), and one test function is written per case. The test replays the transaction on
the EVM and compares status, return data and storage with EVMYulLean's outcome (see src/DiffBase.sol).
A creation case ("kind": "deploy") comes with its bytecode, which compile_objects.py compiled
before EVMYulLean ran it; its test deploys that bytecode with the constructor arguments and compares
status, the deployed code (or the revert data) and the new contract's storage. If the case also calls
the new contract, the call's status, return data and storage are compared instead of the code.

The solc binary is taken from $SOLC, or `solc` on the PATH; its version must match foundry.toml.
"""

import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def pinned(key):
    with open(os.path.join(HERE, "foundry.toml")) as f:
        m = re.search(rf'^{key}\s*=\s*"([^"]+)"', f.read(), re.M)
    if not m:
        sys.exit(f"{key} not found in foundry.toml")
    return m.group(1)


def check_solc(solc, version):
    out = subprocess.run([solc, "--version"], capture_output=True, text=True, check=True).stdout
    if f"Version: {version}+" not in out:
        sys.exit(f"{solc} is not solc {version}:\n{out}")


def compile_yul(solc, evm_version, name, text):
    # Plain --strict-assembly, not --standard-json: for Yul, standard JSON produces no bytecode when
    # there is any warning (for example on tstore, or on a switch with only a default case).
    # Without --optimize, solc runs no Yul optimizer steps on the program.
    proc = subprocess.run(
        [solc, "--strict-assembly", "--evm-version", evm_version, "--bin", "-"],
        input=text, capture_output=True, text=True,
    )
    m = re.search(r"Binary representation:\n([0-9a-f]*)\n", proc.stdout)
    if proc.returncode != 0 or not m:
        sys.exit(f"solc rejected case {name}:\n{proc.stdout}{proc.stderr}")
    return m.group(1)


def hexstr(h):
    """`0x...` from EVMYulLean to the digits of a Solidity hex literal."""
    return h[2:]


def word(h):
    return f"bytes32(uint256({h}))"


def words_array(var, hs):
    lines = [f"        bytes32[] memory {var} = new bytes32[]({len(hs)});"]
    lines += [f"        {var}[{i}] = {word(h)};" for i, h in enumerate(hs)]
    return lines


def test_function(case, code):
    name = case["name"]
    lean = case["lean"]
    lines = [f"    function test_{name}() public {{"]
    lines += words_array("slots", [k for k, _ in case["storage"]])
    lines += words_array("vals", [v for _, v in case["storage"]])
    lines.append(
        "        Case memory c = Case("
        f'hex"{code}", address(uint160({case["caller"]})), {case["value"]}, '
        f'hex"{hexstr(case["calldata"])}", slots, vals);'
    )
    status = lean["status"]
    if status == "success":
        lines += words_array("expSlots", [k for k, _ in lean["storage"]])
        lines += words_array("expVals", [v for _, v in lean["storage"]])
        lines.append(f'        expectSuccess(c, hex"{hexstr(lean["returndata"])}", expSlots, expVals);')
    elif status == "revert":
        lines.append(f'        expectRevert(c, hex"{hexstr(lean["returndata"])}");')
    else:
        lines.append(f"        expectLeanError(c, {json.dumps(status)});")
    lines.append("    }")
    return "\n".join(lines)


def deploy_function(case):
    name = case["name"]
    lean = case["lean"]
    lines = [f"    function test_{name}() public {{"]
    lines += words_array("slots", [])
    lines += words_array("vals", [])
    lines.append(
        "        Case memory c = Case("
        f'hex"{hexstr(case["creation"])}", address(uint160({case["caller"]})), {case["value"]}, '
        f'hex"{hexstr(case["args"])}", slots, vals);'
    )
    status = lean["status"]
    if status == "success" and "call" in case:
        # EVMYulLean must agree on the call too; an error of its own is always a difference.
        called = case["leanCall"]
        if called["status"] not in ("success", "revert"):
            lines.append(f"        expectDeployLeanError(c, {json.dumps(called['status'])});")
        else:
            ok = called["status"] == "success"
            storage = called["storage"] if ok else lean["storage"]
            lines += words_array("expSlots", [k for k, _ in storage])
            lines += words_array("expVals", [v for _, v in storage])
            lines.append(
                f'        expectDeployAndCall(c, hex"{hexstr(case["call"])}", {str(ok).lower()}, '
                f'hex"{hexstr(called["returndata"])}", expSlots, expVals);'
            )
    elif status == "success":
        lines += words_array("expSlots", [k for k, _ in lean["storage"]])
        lines += words_array("expVals", [v for _, v in lean["storage"]])
        lines.append(f'        expectDeploy(c, hex"{hexstr(lean["returndata"])}", expSlots, expVals);')
    elif status == "revert":
        lines.append(f'        expectDeployRevert(c, hex"{hexstr(lean["returndata"])}");')
    else:
        lines.append(f"        expectDeployLeanError(c, {json.dumps(status)});")
    lines.append("    }")
    return "\n".join(lines)


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    cases_path, out_path = sys.argv[1:]
    solc = os.environ.get("SOLC", "solc")
    check_solc(solc, pinned("solc_version"))
    evm_version = pinned("evm_version")
    with open(cases_path) as f:
        cases = json.load(f)
    tests = [
        deploy_function(c) if c.get("kind") == "deploy"
        else test_function(c, compile_yul(solc, evm_version, c["name"], c["yul"]))
        for c in cases
    ]
    header = [
        "// SPDX-License-Identifier: Apache-2.0",
        "// Generated by difftest/gen.py from the output of `lake exe yulDiff`. Do not edit.",
        f"pragma solidity {pinned('solc_version')};",
        "",
        'import {DiffBase} from "../src/DiffBase.sol";',
        "",
        "contract DiffTest is DiffBase {",
    ]
    with open(out_path, "w") as f:
        f.write("\n".join(header) + "\n" + "\n\n".join(tests) + "\n}\n")
    print(f"wrote {len(tests)} tests to {out_path}")


if __name__ == "__main__":
    main()
