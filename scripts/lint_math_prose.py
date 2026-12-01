"""Directed prose/notation lint for the atlas papers. Informational, exit 0."""
from __future__ import annotations

import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = [
    "ATLAS.md", "HYPOTHESES.md", "MEGA_REPORT.md", "AGENTS.md",
    "papers/suite", "white-paper", "docs", "lean/README.md", "tsotchke/REPO_MAP.md",
]

def files():
    for t in TARGETS:
        p = ROOT / t
        if p.is_file():
            yield p
        elif p.is_dir():
            yield from p.rglob("*.md")
            yield from p.rglob("*.tex")

findings = []
for p in files():
    if ".lake" in p.parts or p.name in {"MANIFEST.sha256"}:
        continue
    try:
        lines = p.read_text(encoding="utf-8").splitlines()
    except UnicodeDecodeError:
        continue
    for n, line in enumerate(lines, 1):
        if line.lstrip().startswith(("```", "~~~")):
            continue
        if "\ufffd" in line:
            findings.append((p, n, "replacement-char", line.strip()[:120]))
        if "??" in line:
            findings.append((p, n, "double-question", line.strip()[:120]))
        if re.search(r"(?<![$`])\bErdos\b", line):
            findings.append((p, n, "ascii-Erdos", line.strip()[:120]))
        if re.search(r"(?<![`$])(<=|>=|->)(?![`$])", line):
            findings.append((p, n, "ascii-operator", line.strip()[:120]))
        dollars = len(re.findall(r"(?<!\\)\$", line))
        if dollars % 2 == 1 and "$$" not in line and "$" in line:
            findings.append((p, n, "odd-dollar", line.strip()[:120]))

summary = {}
for _, _, kind, _ in findings:
    summary[kind] = summary.get(kind, 0) + 1
print(json.dumps({"total": len(findings), "by_kind": summary}, indent=2))
for p, n, kind, line in findings[:60]:
    print(f"{p.relative_to(ROOT)}:{n}\t{kind}\t{line}")
