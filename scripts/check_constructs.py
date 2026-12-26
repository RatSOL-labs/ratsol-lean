#!/usr/bin/env python3
"""Check the result `ratsol verify` gives for each Solidity construct in test/Constructs.

Usage: python3 scripts/check_constructs.py [--results <file>] [<contract> ...]

Every `<Contract>.spec` in test/Constructs is a specification its contract meets, as far as
one can be written (see the README there). A line

    <clause> // wrong: <other clause>

makes a second specification, with the other clause in place of the first, which the contract does not
meet. `ratsol verify` runs on both, and the two statuses are compared with the tables in
test/Constructs/README.md. For an UNSUPPORTED contract, both reasons must hold what the last table
there says: the construct's name, file and line. Exits non-zero on any difference. Without arguments it checks every
contract, which takes about 40 minutes.

`--results` also writes what each run gave, with the reason, to a JSON file.

`ratsol` is the one $RATSOL names, or the one on PATH. It runs with this checkout as its Lean core,
which must be built, and with the cvc5 it finds; without one, nothing is DISPROVED.
"""
import argparse
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CONSTRUCTS = ROOT / "test" / "Constructs"
WRONG = re.compile(r"^(\s*)\S.* // wrong: (.*)$", re.MULTILINE)
# An empty variable counts as unset, as for ratsol itself.
RATSOL = os.environ.get("RATSOL") or "ratsol"
# Seconds after which a run counts as one without a result.
TIME_LIMIT = 900


def sources() -> dict[str, str]:
    """The source file of each contract."""
    found = {}
    for file in sorted(CONSTRUCTS.glob("*.sol")):
        for name in re.findall(r"^contract (\w+)", file.read_text(), re.MULTILINE):
            found[name] = file.name
    return found


def expected() -> dict[str, tuple[str, str]]:
    """The two statuses of each contract in the README's tables: the correct specification's, then
    the wrong one's."""
    row = re.compile(r"^\| [^|]*\| `(\w+)` \| (\w[\w ]*?) \| (\w[\w ]*?) \|", re.MULTILINE)
    return {name: (good, bad) for name, good, bad in row.findall((CONSTRUCTS / "README.md").read_text())}


def expected_reasons() -> dict[str, str]:
    """What the reason holds for each contract in the README's last table."""
    row = re.compile(r"^\| `(\w+)` \| `` (.+) `` \|$", re.MULTILINE)
    return dict(row.findall((CONSTRUCTS / "README.md").read_text()))


def verify(source: str, contract: str, spec: str) -> dict:
    """What `ratsol verify` gives for `contract` against the text `spec`."""
    with tempfile.TemporaryDirectory() as work:
        file = pathlib.Path(work) / f"{contract}.spec"
        file.write_text(spec)
        command = [RATSOL, "verify", source, "--contract", contract,
                   "--spec", str(file), "--lean-dir", str(ROOT), "--json"]
        # in a process group of its own, so that Lean, which ratsol starts, stops with it
        run = subprocess.Popen(command, cwd=CONSTRUCTS, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, text=True, start_new_session=True)
        try:
            stdout, stderr = run.communicate(timeout=TIME_LIMIT)
        except subprocess.TimeoutExpired:
            return {"status": "TIMEOUT", "reason": f"no result after {TIME_LIMIT} seconds"}
        finally:
            if run.poll() is None:
                os.killpg(run.pid, signal.SIGKILL)
                run.wait()
    if not stdout:
        raise SystemExit(f"ratsol verify failed on {contract}:\n{stderr}")
    return json.loads(stdout)


def main() -> int:
    parser = argparse.ArgumentParser(description="Check the results for test/Constructs.")
    parser.add_argument("--results", type=pathlib.Path)
    parser.add_argument("contracts", nargs="*")
    args = parser.parse_args()
    source, table, results, failed = sources(), expected(), {}, False
    reasons = expected_reasons()
    names = sorted(p.stem for p in CONSTRUCTS.glob("*.spec"))
    if unknown := [n for n in args.contracts if n not in names]:
        raise SystemExit(f"no specification in test/Constructs for {', '.join(unknown)}")
    if unused := sorted(set(table) - set(names)):
        raise SystemExit(f"the table has contracts without a specification: {', '.join(unused)}")
    refused = {n for n, statuses in table.items() if "UNSUPPORTED" in statuses}
    if differ := sorted(refused ^ set(reasons)):
        raise SystemExit(f"UNSUPPORTED or with a reason, but not both: {', '.join(differ)}")
    if shutil.which(RATSOL) is None:
        raise SystemExit(f"{RATSOL} not found: set RATSOL to the ratsol command")
    for name in args.contracts or names:
        spec = (CONSTRUCTS / f"{name}.spec").read_text()
        wrong, changed = WRONG.subn(r"\1\2", spec)
        if changed != 1:
            raise SystemExit(f"{name}.spec must have one line with `// wrong:`, not {changed}")
        runs = [verify(source[name], name, text) for text in (spec, wrong)]
        statuses = tuple(r["status"] for r in runs)
        ok = table.get(name) == statuses
        named = name not in reasons or all(reasons[name] in (r["reason"] or "") for r in runs)
        failed = failed or not ok or not named
        note = "" if ok else f" (the table has {' / '.join(table.get(name, ('nothing',)))})"
        print(f"{'OK  ' if ok else 'DIFF'} {name}: {' / '.join(statuses)}{note}", flush=True)
        if not named:
            print(f"DIFF {name}: the reason does not have: {reasons[name]}\n     {runs[0]['reason']}")
        results[name] = {"correct": runs[0], "wrong": runs[1]}
        if args.results:
            args.results.write_text(json.dumps(results, indent=1) + "\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
