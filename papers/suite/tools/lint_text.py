#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Typography and notation lint for the paper sources (papers/suite/p*/src/*.md, common/*.md).

Outside code spans, fenced code, math and URLs it flags: Erdos/Erdös (must be Erdős); ASCII
comparison or arrow operators (<=, >=, ->, =>, !=); a spaced hyphen used as a dash; TeX-style
subscripts written outside math (r_3(N)); "beta_k", "r_k" spelled in ASCII. Exit 1 if anything is
found.

Inside math it flags: Unicode operators or Greek letters (≤ ≥ − → β …; write \\le, -, \\to, \\beta);
upright function names written without a backslash (log, exp, lim, inf, sup, max, min, liminf).
Everywhere (outside code) it flags: an odd number of unescaped $ on a line; a repeated word
("the the"); a hyphen-minus before a digit used as a minus sign; Unicode subscripts in hand-written
sources (use $r_3$, not r₃; generated tables may use them). In code spans it checks that every
repository path that looks like a file (has a "/" and an extension, no wildcard) exists.
Usage: lint_text.py [--quiet]"""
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
SOURCE_PROSE_RULES = [
    ("abbreviated versus in prose (write 'versus')", re.compile(r"\bvs\.?(?=\s|$|[,;:\)])")),
    ("abbreviated iff in prose (write 'if and only if')", re.compile(r"\biff\b")),
]

ROOT = SUITE.parents[1]
MATH_RULES = [
    ("Unicode symbol in math", re.compile(r"[≤≥−→←≠≈×·…βαδθσπ∞∑√]")),
    ("function name without backslash in math", re.compile(r"(?<![\\a-zA-Z])(?:log|exp|lim|liminf|limsup|inf|sup|max|min)(?![a-zA-Z])")),
    ("\\ln in math (notation: \\log is natural)", re.compile(r"\\ln(?![a-zA-Z])")),
    ("ambiguous multi-digit log base (write \\log_{b} x)", re.compile(r"\\log_[0-9][0-9]")),
    ("unbraced math font macro (use \\mathcal{X}/\\mathbb{X})", re.compile(r"\\math(?:bb|cal|frak|rm|bf)\s+[A-Za-z]")),
    ("ASCII double-dot range in math (use \\text{--} or \\dots)", re.compile(r"(?<!\.)\.\.(?!\.)")),
]
LINK = re.compile(r"\]\(([^)\s]+)\)")
PLAIN_RULES = [
    ("repeated word", re.compile(r"\b(the|a|an|of|to|in|is|and|for)\s+\1\b", re.I)),
    ("hyphen as minus sign", re.compile(r"(?:^|(?<=[\s(=]))-(?=\d)")),
]
SUBSCRIPT = ("Unicode subscript in source", re.compile(r"[₀-₉ₖₘₙ]"))
PATH = re.compile(r"`([A-Za-z0-9_.\-/]+/[A-Za-z0-9_.\-]+\.[A-Za-z]{1,5})`")

def maths(line):
    out = re.findall(r"\$\$(.*?)\$\$", line)
    out += re.findall(r"(?<![\\$])\$([^$]+)\$", re.sub(r"\$\$.*?\$\$", " ", line))
    return out

def strip(line):
    line = re.sub(r"`[^`]*`", " C ", line)            # code spans
    line = re.sub(r"\$\$.*?\$\$", " M ", line)        # display math on one line
    line = re.sub(r"(?<!\\)\$[^$]*\$", " M ", line)   # inline math
    line = re.sub(r"https?://\S+", " ", line)         # URLs
    line = re.sub(r"<!--.*?-->", " ", line)          # comments
    line = re.sub(r"\{\{[^}]*\}\}", " ", line)        # fact placeholders
    line = re.sub(r"\[@[^\]]*\]", " ", line)          # citations
    line = re.sub(r"\S+\.(?:md|py|lean|tsv|csv|json|txt|cpp|yml|pdf)\b", " ", line)  # file names
    return line

def lint(paths, profile="paper"):
    """profile 'paper': every rule; 'repo': only spelling, $, repeated words, math names, missing paths."""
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
            rel = p.relative_to(SUITE) if SUITE in p.parents else p.relative_to(ROOT)
            def hit(name, txt, m):
                hits.append((rel, n, name, txt[max(0, m.start() - 30):m.end() + 30].strip()))
            rules = RULES + PLAIN_RULES if profile == "paper" else [RULES[0], PLAIN_RULES[0]]
            for name, rx in rules:
                for m in rx.finditer(s): hit(name, s, m)
            if profile == "paper" and not str(rel).startswith("generated"):
                for m in SUBSCRIPT[1].finditer(s): hit(SUBSCRIPT[0], s, m)
                for name, rx in SOURCE_PROSE_RULES:
                    for m in rx.finditer(s): hit(name, s, m)
            nocode = re.sub(r"`[^`]*`", " ", line)
            if len(re.findall(r"(?<!\\)\$", nocode)) % 2:
                hits.append((rel, n, "odd number of $", nocode[:60].strip()))
            for mtxt in maths(nocode):
                for name, rx in (MATH_RULES if profile == "paper" else MATH_RULES[1:]):
                    for m in rx.finditer(mtxt): hit(name, mtxt, m)
                if profile == "paper" and line.lstrip().startswith("|"):
                    for m in re.finditer(r"(?<!\\)\|", mtxt):
                        hit("unescaped pipe in table math (use \\lvert/\\rvert or \\mid)", mtxt, m)
            for m in LINK.finditer(line):
                target = m.group(1).split("#")[0]
                if not target or target.startswith(("http", "mailto:")): continue
                if not any((b / target).exists() for b in (p.parent, SUITE, ROOT)):
                    hits.append((rel, n, "broken relative link", target))
            for m in PATH.finditer(line):
                path = m.group(1)
                if "*" in path or path.startswith(("http", "../", "/")): continue  # absolute paths are machine-local
                bases = [ROOT, SUITE] + [q for q in p.resolve().parents if ROOT in q.parents or q == ROOT]
                if not any((b / path).exists() for b in bases):
                    hits.append((rel, n, "missing repository path", path))
    return hits

REPO_GLOBS = ["grok-dossier/*.md", "grok-dossier/lab/**/*.md", "grok-dossier/lean-*/**/*.md", "grok-dossier/lean-*/*.md",
              "papers/suite/README.md", "docs/SYSTEM_DESIGN.md"]
REPO_SKIP = ("edition", "OPEN_ISSUES_REGISTER", "SOURCES.md", "tools/report_table", ".lake")  # frozen, vendored or generated from registers

if __name__ == "__main__":
    paths = sorted(SUITE.glob("p*/src/*.md")) + sorted(SUITE.glob("common/*.md")) + sorted(SUITE.glob("generated/*.md"))
    hits = lint(paths)
    if "--repo" in sys.argv:
        rp = sorted({q for g in REPO_GLOBS for q in ROOT.glob(g) if not any(k in str(q) for k in REPO_SKIP)})
        hits += lint(rp, "repo"); paths += rp
    if "--quiet" not in sys.argv:
        for h in hits: print(f"{h[0]}:{h[1]}: {h[2]}: …{h[3]}…")
    print(f"lint_text: {len(hits)} findings in {len(paths)} files")
    sys.exit(1 if hits else 0)
