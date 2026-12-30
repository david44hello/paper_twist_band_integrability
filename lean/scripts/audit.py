#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 1.00 - Match the compared declarations against the claim map and audit the actual Lean reports.
"""Check the printed kernel dependencies of the twist band results."""
import argparse
import csv
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|extern|implemented_by|csimp|"
                 r"debug\.skipKernelTC|Lean\.ofReduceBool|Lean\.trustCompiler)\b|\bdecide\s+\+native\b")
MATCH = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*$")


def claims():
    with (ROOT / "CLAIM_MAP.tsv").open(encoding="utf-8") as source:
        rows = list(csv.DictReader(source, delimiter="\t", strict=True))
    compared = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    config = json.loads((ROOT / "comparator.json").read_text())
    if not compared or compared != config["theorem_names"] or set(config["permitted_axioms"]) != ALLOWED:
        raise ValueError("Comparison configuration disagrees with the claim map or allowed axioms")
    names = [row["lean_declaration"] for row in rows]
    if len(set(names)) != len(names) or not all(names):
        raise ValueError("Missing or repeated claim name")
    return rows, compared


def scan(compared):
    for path in ROOT.rglob("*.lean"):
        if ".lake" in path.parts or ".git" in path.parts:
            continue
        text = path.read_text()
        if path == ROOT / "RegistryChallenge.lean":
            text, count = re.subn(r" := by sorry$", "", text, flags=re.MULTILINE)
            if count != len(compared):
                raise ValueError("Unexpected number of comparison targets")
        match = BAD.search(text)
        if match:
            raise ValueError(f"{path} contains {match.group()}")
    print("PASS Lean source scan")


def parse(text, expected):
    found = {}
    for line in text.splitlines():
        match = MATCH.fullmatch(line)
        if not match:
            continue
        name, raw = match.groups()
        used = {item.strip() for item in (raw or "").split(",") if item.strip()}
        if used - ALLOWED or name in found:
            raise ValueError(f"Unexpected axiom or repeated report for {name} {sorted(used)}")
        found[name] = sorted(used)
    if set(found) != set(expected):
        raise ValueError(f"Unexpected or absent reports {set(expected) ^ set(found)}")
    return found


def report(rows, results):
    lines = ["# Kernel dependencies", "",
             "The explicit theorem inputs are listed separately in the claim map.", "",
             "| Claim | Lean declaration | Kernel axioms |", "| --- | --- | --- |"]
    for row in rows:
        name = row["lean_declaration"]
        axioms = ", ".join(results[name]) or "none"
        lines.append(f"| {row['paper_claim']} | {name} | {axioms} |")
    body = "\n".join(lines) + "\n"
    path = ROOT / "AUDIT.md"
    if path.exists() and path.read_text() != body:
        raise ValueError("The recorded audit disagrees with this run")
    if not path.exists():
        path.write_text(body)
    print(body)


def test():
    parse("'demo' depends on axioms: [propext]", ["demo"])
    for bad_text in ("", "'demo' depends on axioms: [sorryAx]"):
        try:
            parse(bad_text, ["demo"])
        except ValueError:
            continue
        raise RuntimeError("Bad report accepted")
    print("PASS audit tests")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scan", action="store_true")
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        return test()
    rows, compared = claims()
    scan(compared)
    if args.scan:
        return
    output = subprocess.run(["lake", "--no-cache", "env", "lean", "PrintAxioms.lean"],
                            cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True)
    print(output.stdout)
    report(rows, parse(output.stdout, [row["lean_declaration"] for row in rows]))


if __name__ == "__main__":
    main()
