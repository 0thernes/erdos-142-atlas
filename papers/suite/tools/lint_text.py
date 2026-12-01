#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Typography and notation lint for the paper sources (papers/suite/p*/src/*.md, common/*.md).

Outside code spans, fenced code, math and URLs it flags: Erdos/Erdös (must be Erdős); ASCII
comparison or arrow operators (<=, >=, ->, =>, !=); a spaced hyphen used as a dash; TeX-style
subscripts written outside math (r_3(N)); "beta_k", "r_k" spelled in ASCII. Exit 1 if anything is
found. Usage: lint_text.py [--quiet]"""
import re, sys
from pathlib import Path

SUITE = Path(__file__).resolve().parents[1]
RULES = [
    ("Erdős spelling", re.compile(r"Erd(?:o|ö|\\\"o)s(?!-142-atlas|142|_)")),
    ("ASCII operator", re.compile(r"(?<![<>=!-])(?:<=|>=|->|=>|!=)(?![<>=])")),
    ("spaced hyphen as dash", re.compile(r"\w - \w")),
    ("subscript outside math", re.compile(r"\b(?:r|beta|f|alpha|SA|L)_\{?[0-9kKDNmj]")),
    ("ASCII Greek", re.compile(r"\b(?:beta|alpha|theta|delta|sigma)\((?:\d|[kDN])")),
]

def strip(line):
    line = re.sub(r"`[^`]*`", " ", line)              # code spans
    line = re.sub(r"\$\$.*?\$\$", " ", line)          # display math on one line
    line = re.sub(r"(?<!\\)\$[^$]*\$", " ", line)     # inline math
    line = re.sub(r"https?://\S+", " ", line)         # URLs
    line = re.sub(r"<!--.*?-->", " ", line)          # comments
    line = re.sub(r"\{\{[^}]*\}\}", " ", line)        # fact placeholders
    line = re.sub(r"\[@[^\]]*\]", " ", line)          # citations
    line = re.sub(r"\S+\.(?:md|py|lean|tsv|csv|json|txt|cpp|yml|pdf)\b", " ", line)  # file names
    return line

def lint(paths):
    hits = []
    for p in paths:
        fence = False; inmath = False
        for n, line in enumerate(p.read_text(encoding="utf-8").split("\n"), 1):
            if line.startswith("```"): fence = not fence; continue
            if fence: continue
            if line.strip() == "$$": inmath = not inmath; continue
            if inmath: continue
            if line.startswith(("title:", "subtitle:", "  - \"", "date:")) and "Erd" not in line: continue
            s = strip(line)
            for name, rx in RULES:
                for m in rx.finditer(s):
                    hits.append((p.relative_to(SUITE), n, name, s[max(0, m.start() - 30):m.end() + 30].strip()))
    return hits

if __name__ == "__main__":
    paths = sorted(SUITE.glob("p*/src/*.md")) + sorted(SUITE.glob("common/*.md")) + sorted(SUITE.glob("generated/*.md"))
    hits = lint(paths)
    if "--quiet" not in sys.argv:
        for h in hits: print(f"{h[0]}:{h[1]}: {h[2]}: …{h[3]}…")
    print(f"lint_text: {len(hits)} findings in {len(paths)} files")
    sys.exit(1 if hits else 0)
