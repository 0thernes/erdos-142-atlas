# SPDX-License-Identifier: Apache-2.0
"""Check a counting transcript against the recorded inputs and axiom reports.

This is a consistency check. Run replay.py separately for kernel verification.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from replay import HERE, SIBLINGS, MODULES


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data.replace(b"\r\n", b"\n")).hexdigest()


def verify(report, record, saved=False):
    lines = report.splitlines()
    require(lines and lines[0].startswith("Lean (version 4.35.0,"), "Lean version mismatch")
    if saved:
        require(lines[0] == record["lean"], "unexpected recorded toolchain")
    require(len(MODULES) == len(set(MODULES)) == 16, "expected 16 distinct modules")
    require(set(record["inputs"]) == set(MODULES), "module set mismatch")
    require(set(record["reports"]) == set(MODULES), "axiom report index mismatch")
    pos = 1
    count = 0
    for name in MODULES:
        path = (HERE.parent / SIBLINGS[name] if name in SIBLINGS else HERE) / (name + ".lean")
        actual = digest(path.read_bytes())
        require(actual == record["inputs"][name], "changed source " + name)
        require(pos < len(lines) and lines[pos] == f"Compiling {name} {actual}",
                "missing or stale compiler entry for " + name)
        pos += 1
        statements = {}
        while pos < len(lines) and lines[pos].startswith("'"):
            match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", lines[pos])
            require(match, "malformed axiom report at line " + str(pos + 1))
            theorem, values = match.groups()
            dependencies = values.split(", ") if values else []
            require(set(dependencies) <= {"propext", "Classical.choice", "Quot.sound"},
                    "unexpected axiom for " + theorem)
            require(theorem not in statements, "duplicate axiom report for " + theorem)
            statements[theorem] = dependencies
            pos += 1
            count += 1
        require(statements == record["reports"][name], "changed axiom reports for " + name)
    require(count == 51, "expected 51 explicit axiom reports")
    tail = ["Replaying " + name for name in MODULES] + [
        "Compiled and replayed 16 modules.",
        "The general upper bound in Accounting.lean assumes StageExists.",
        "Credit.sharp_count requires the charge budget and degree bound.",
    ]
    require(lines[pos:] == tail, "missing or unexpected replay results or scope statements")
    if saved:
        require(digest(report.encode()) == record["transcript_sha256"], "transcript hash mismatch")


def control(report, record):
    bad = [
        report.replace("Replaying Credit\n", ""),
        report.replace("Replaying Ports\n", "Replaying Cover\n"),
        report.replace("Compiling Cover ", "Compiling Cover f", 1),
        report.replace("propext", "sorryAx", 1),
        re.sub(r"(?m)^'.*?depends on axioms: .*?\n", "", report, count=1),
        report.replace("assumes StageExists.", "is unconditional."),
    ]
    for variant in bad:
        require(variant != report, "ineffective negative control")
        try:
            verify(variant, record)
        except ValueError:
            continue
        raise ValueError("accepted a corrupted transcript")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, help="also compare a separately produced replay log")
    args = parser.parse_args()
    record = json.loads((HERE / "replay-record.json").read_text(encoding="utf8"))
    require(digest((HERE / "replay.py").read_bytes()) == record["replay_script_sha256"],
            "the replay script has changed")
    papers = json.loads((HERE / "paper-rebuild.json").read_text(encoding="utf8"))["studies"]
    require(set(papers) == {"Sharp", "Unmatched"}, "missing manuscript")
    for title, count in [("Sharp", 6), ("Unmatched", 3)]:
        entry = papers[title]
        require(entry["tex"] == digest((HERE / (title + ".tex")).read_bytes()),
                "changed source " + title)
        pdf = (HERE / (title + ".pdf")).read_bytes()
        require(hashlib.sha256(pdf).hexdigest() == entry["published"]["sha256"],
                "changed PDF " + title)
        require(not entry["diff"] and not entry["issues"], "paper build errors " + title)
        for key in ("page_text", "page_render_100dpi"):
            require(len(entry["published"][key]) == count, "page count mismatch " + title)
        for key in ("pages", "page_text", "page_render_100dpi", "author", "title", "uris"):
            require(entry["published"][key] == entry["rebuilt"][key],
                    "rebuild mismatch " + title + " " + key)
    report = (HERE / "full-replay.txt").read_text(encoding="utf8")
    verify(report, record, saved=True)
    control(report, record)
    if args.log:
        verify(args.log.read_text(encoding="utf-8-sig"), record)
        print("Supplied transcript matches the recorded Lean sources, reports and replay steps.")
    for script, expected in [("check_blocks.py", "checks.txt"),
                             ("verify_unmatched.py", "unmatched-checks.txt")]:
        cmd = [sys.executable, "-B", str(HERE / script)]
        if script == "check_blocks.py":
            cmd.append("--table")
        output = subprocess.check_output(cmd, cwd=HERE)
        require(digest(output) == digest((HERE / expected).read_bytes()), "changed output " + script)
    print("Verified 16 source hashes, 51 axiom reports, both exact tables and six negative controls.")
    print("This checks consistency. Use replay.py to run Lean and leanchecker.")


if __name__ == "__main__":
    main()
