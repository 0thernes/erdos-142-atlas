"""Directed prose/notation lint for the atlas papers. Informational, exit 0.

Code spans and inline math are stripped before the prose checks, so the report is
about prose only.
"""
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
        if line.lstrip().startswith(("```", "~~~")) or "$py" in line:
            continue
        prose = re.sub(r"`[^`]*`", "", line)
        prose = re.sub(r"\$[^$]*\$", "", prose)
        if "\ufffd" in prose:
            findings.append((p, n, "replacement-char", prose.strip()[:120]))
        if "??" in prose:
            findings.append((p, n, "double-question", prose.strip()[:120]))
        if re.search(r"(?<![$`])\bErdos\b", prose):
            findings.append((p, n, "ascii-Erdos", prose.strip()[:120]))
        if re.search(r"(?<![\w])(<=|>=|->)(?![\w])", prose):
            findings.append((p, n, "ascii-operator", prose.strip()[:120]))
        if prose.count("$") % 2 == 1 and "$$" not in prose:
            findings.append((p, n, "odd-dollar", prose.strip()[:120]))

summary = {}
for _, _, kind, _ in findings:
    summary[kind] = summary.get(kind, 0) + 1
print(json.dumps({"total": len(findings), "by_kind": summary}, indent=2))
for p, n, kind, line in findings[:80]:
    print(f"{p.relative_to(ROOT)}:{n}\t{kind}\t{line}")
