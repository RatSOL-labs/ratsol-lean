#!/usr/bin/env python3
"""Check that the examples get the same result with each supported release of solc.

Usage: python3 scripts/check_solc_versions.py <path-to-ratsol-examples> [--solc <version>]... [<contract> ...]

For each version, by default the oldest that is supported, the first one for cancun and the latest, this
copies the examples to a temporary project that sets the version, in `pragma solidity` and in
foundry.toml, with the EVM version that goes with it. It installs that solc with `ratsol setup` and runs
`ratsol verify`: an example must be PROVED, and a mutant, against the specification of the example,
DISPROVED. Exits non-zero on any other result. Without contracts it checks every example and mutant,
one at a time, which takes more than an hour for each version, and up to 8.4 GB of memory for Sale.

`ratsol` is the one $RATSOL names, or the one on PATH. It runs with this checkout as its Lean core,
which must be built.
"""
import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
RELEASES = {r["version"]: r for r in json.loads((ROOT / "solc-versions.json").read_text())}
# RATSOL_SOLC would name one version for all.
ENV = {k: v for k, v in os.environ.items() if k != "RATSOL_SOLC"}
# An empty variable counts as unset, as for ratsol itself.
RATSOL = os.environ.get("RATSOL") or "ratsol"
# The first release that compiles an example, where that is not the oldest one. Budget has a custom error
# in `require`, which needs 0.8.26 via IR.
NEEDS = {"Budget": "0.8.26"}


def number(version: str) -> tuple[int, ...]:
    return tuple(map(int, version.split(".")))


def default_versions() -> list[str]:
    versions = list(RELEASES)
    first_cancun = next(v for v in versions if RELEASES[v]["evmVersion"] == "cancun")
    return [versions[0], first_cancun, versions[-1]]


def copy_examples(examples: pathlib.Path, project: pathlib.Path, version: str) -> None:
    """Copies the sources and the specifications, set to `version`. Each mutant gets a specification: the
    one of its example, whose name its own starts with."""
    shutil.copytree(examples / "src", project / "src")
    shutil.copytree(examples / "spec", project / "spec")
    for source in (project / "src").rglob("*.sol"):
        text, n = re.subn(r"(pragma solidity )[^;]*;", rf"\g<1>{version};", source.read_text())
        if n != 1:
            raise SystemExit(f"{source.name} does not have one pragma solidity")
        source.write_text(text)
    settings = (examples / "foundry.toml").read_text()
    for key, value in [("solc_version", version), ("evm_version", RELEASES[version]["evmVersion"])]:
        settings, n = re.subn(rf'^{key} = ".*"$', f'{key} = "{value}"', settings, flags=re.MULTILINE)
        if n != 1:
            raise SystemExit(f"foundry.toml does not set {key}")
    (project / "foundry.toml").write_text(settings)
    specs = {s.stem: s.read_text() for s in (project / "spec").glob("*.spec")}
    for mutant in (project / "src" / "mutants").glob("*.sol"):
        example = max((name for name in specs if mutant.stem.startswith(name)), key=len)
        spec, n = re.subn(rf"^spec {example}\b", f"spec {mutant.stem}", specs[example], flags=re.MULTILINE)
        if n != 1:
            raise SystemExit(f"{example}.spec does not start with its name")
        (project / "spec" / f"{mutant.stem}.spec").write_text(spec)


def status(project: pathlib.Path, source: pathlib.Path) -> tuple[str, str]:
    """The status `ratsol verify` gives the contract in `source`, and the reason."""
    out = subprocess.run(
        [RATSOL, "verify", str(source.relative_to(project)), "--json", "--lean-dir", str(ROOT)],
        cwd=project, env=ENV, capture_output=True, text=True,
    )
    try:
        result = json.loads(out.stdout)
    except json.JSONDecodeError:
        return "no result", out.stderr.strip()
    return result["status"], result.get("reason") or ""


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("examples", type=pathlib.Path)
    parser.add_argument("--solc", action="append", choices=list(RELEASES), metavar="<version>")
    parser.add_argument("contracts", nargs="*")
    args = parser.parse_args()
    examples = args.examples.resolve()
    known = {s.stem for s in (examples / "src").rglob("*.sol")}
    if unknown := set(args.contracts) - known:
        raise SystemExit(f"no such example: {', '.join(sorted(unknown))}")
    failed = False
    for version in args.solc or default_versions():
        with tempfile.TemporaryDirectory(prefix="ratsol-solc-") as directory:
            project = pathlib.Path(directory).resolve()
            copy_examples(examples, project, version)
            subprocess.run([RATSOL, "setup", "--lean-dir", str(ROOT)], cwd=project, env=ENV, check=True,
                           stdout=subprocess.DEVNULL)
            sources = sorted((project / "src").glob("*.sol")) + sorted((project / "src" / "mutants").glob("*.sol"))
            for source in sources:
                name = source.stem
                if args.contracts and name not in args.contracts:
                    continue
                if name in NEEDS and number(version) < number(NEEDS[name]):
                    print(f"skip {version} {name}: needs solc {NEEDS[name]}", flush=True)
                    continue
                expected = "DISPROVED" if source.parent.name == "mutants" else "PROVED"
                got, reason = status(project, source)
                failed |= got != expected
                print(f"{'ok  ' if got == expected else 'DIFF'} {version} {name}: {got}", flush=True)
                if got != expected:
                    print(f"     expected {expected}; {reason}", flush=True)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
