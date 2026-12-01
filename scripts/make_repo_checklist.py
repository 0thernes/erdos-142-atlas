"""Render the canonical checklist from the complete machine-readable audit."""

import argparse
from collections import Counter
import csv
import io
import json
import os
from pathlib import Path
from tempfile import NamedTemporaryFile

ROOT = Path(__file__).resolve().parent.parent
DEFINITIONS = ROOT / "scripts" / "audit-checks.tsv"
REPORT = ROOT / "docs" / "BUILD_STANDARD_AUDIT.json"
RESULTS = ("pass", "partial", "fail", "na", "unknown")


def validate(report):
    with DEFINITIONS.open(encoding="utf-8", newline="") as source:
        definitions = list(csv.reader((line for line in source if line.strip() and not line.startswith("#")), delimiter="\t"))
    items = report["items"]
    expected = [(key, tier, applies, name) for key, tier, applies, check, name in definitions]
    actual = [(row["id"], row["tier"], row["applies"], row["name"]) for row in items]
    if len({row[0] for row in expected}) != len(expected) or actual != expected:
        raise ValueError("Audit rows must match every vendored check exactly once and in order")
    counts = Counter(row["result"] for row in items)
    if set(counts) - set(RESULTS) or report["counts"] != {key: counts[key] for key in RESULTS}:
        raise ValueError("Audit summary disagrees with its item results")


def projections(report):
    validate(report)
    counts = report["counts"]
    scores = report["score"]
    markdown = [
        f"## Build Standard v{report['standard_version']} audit",
        "",
        (f"Structure **{scores['structure_percent']:.1f}%** · Completion **{scores['completion_percent']:.1f}%** · "
         f"Core complete **{scores['core_completion_percent']:.1f}%** · pass {counts['pass']}, "
         f"partial {counts['partial']}, fail {counts['fail']}, n/a {counts['na']}, unknown {counts['unknown']}"),
        "",
        "| Result | ID | Tier | Item | Detail |",
        "|---|---|---|---|---|",
    ]
    tsv = io.StringIO(newline="")
    writer = csv.writer(tsv, delimiter="\t", lineterminator="\n")
    writer.writerow(["id", "status", "detail", "item", "source"])
    for row in report["items"]:
        writer.writerow([row[key] for key in ("id", "result", "detail", "name", "source")])
        if row["result"] != "na":
            values = [row[key].replace("|", r"\|") for key in ("result", "id", "tier", "name", "detail")]
            markdown.append("| " + " | ".join(values) + " |")
    return {
        ROOT / "docs" / "BUILD_STANDARD_COMPLIANCE.md": ("\n".join(markdown) + "\n").encode(),
        ROOT / "repo-checklist" / "CHECKLIST.tsv": tsv.getvalue().encode(),
        ROOT / "repo-checklist" / "audit-checks.tsv": DEFINITIONS.read_bytes(),
    }


def publish(report, check_only, include_report=False):
    files = projections(report)
    if include_report:
        files[REPORT] = (json.dumps(report, indent=2, ensure_ascii=False, allow_nan=False) + "\n").encode()
    stale = [path for path, content in files.items() if not path.is_file() or path.read_bytes() != content]
    if check_only and stale:
        raise SystemExit("Audit outputs differ: " + ", ".join(path.relative_to(ROOT).as_posix() for path in stale))
    for path in stale:
        # Replace only a fully written file; each invocation has its own scratch name.
        tmp = NamedTemporaryFile(dir=path.parent, prefix=path.name, suffix=".tmp", delete=False)
        scratch = Path(tmp.name)
        try:
            with tmp:
                tmp.write(files[path])
            os.replace(scratch, path)
        finally:
            scratch.unlink(missing_ok=True)
    print(f"{len(report['items'])} checks: " + ", ".join(f"{report['counts'][key]} {key}" for key in RESULTS))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="verify generated outputs without rewriting them")
    args = parser.parse_args()
    publish(json.loads(REPORT.read_text(encoding="utf-8-sig")), args.check)
