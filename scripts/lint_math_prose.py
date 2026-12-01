#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Report and enforce typography, mathematics and structure in the repository prose.

Three families of check.

Prose findings are reading rules.  They say what a human would fix: the ASCII
spelling of a name or a relation where the typeset form is meant, a replacement
character, a doubled question mark attached to a word, an unmatched dollar sign.

Structural findings break a builder, a renderer or a parser: a code fence that
never closes, a LaTeX environment without its end, an invalid or control
character.  These are enforced across the whole repository.

The prose family is enforced against a recorded baseline.  The repository holds
a real amount of prose debt in files that belong to other seats and in text that
quotes source material verbatim; rewriting those would destroy evidence.  The
baseline names every such file, its reason and its count by kind, so the debt is
visible and audited.  A finding in a file that is not listed fails the check, and
a listed file whose counts change also fails, so the baseline shrinks only when
the prose is fixed on purpose.

Usage:
    python scripts/lint_math_prose.py                    # report every finding
    python scripts/lint_math_prose.py --check            # enforce
    python scripts/lint_math_prose.py --update-baseline  # rewrite the baseline
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASELINE = ROOT / "scripts" / "lint_baseline.json"
BT = chr(96)

FENCE = re.compile(r"^ {0,3}(\x60{3,}|~{3,})(.*)$")
COMMENT = re.compile(r"<!--.*?(?:-->|\Z)", re.DOTALL)
TEX_BLOCK = re.compile(
    r"\\begin\{(equation\*?|align(?:at)?\*?|gather\*?|multline\*?|math|displaymath|"
    r"verbatim\*?|lstlisting)\}.*?\\end\{\1\}", re.DOTALL,
)
DISPLAY = re.compile(r"(?<!\\)\$\$.*?(?<!\\)\$\$|\\\[.*?\\\]|\\\(.*?\\\)", re.DOTALL)
MATHML = re.compile(r"<math\b[^>]*>.*?</math\s*>", re.IGNORECASE | re.DOTALL)
GITHUB_MATH = re.compile(r"\$" + BT + r"[^\x60]*" + BT + r"\$")
CODE_SPAN = re.compile(r"(?<!\x60)(\x60+)(?!\x60).*?(?<!\x60)\1(?!\x60)", re.DOTALL)
INLINE_MATH = re.compile(r"(?<![\\$])\$(?![\s$])(?:\\.|[^\\$])*?(?<!\s)\$(?![\d$])", re.DOTALL)
URL_OR_PATH = re.compile(
    r"https?://[^\s<>]+|(?<!\w)[A-Za-z]:(?P<sep>[\\/])(?:[^\\/:*?\"<>|\n]*(?P=sep))*[^\s\\/<>|]*"
    r"|(?<!\w)(?:[\w.-]+/)+[\w./-]+"
)
ASCII_OPERATOR = re.compile(r"<=|>=|->")
ASCII_NAME = re.compile(r"\bErdos\b")
# A money amount, or a ticker, is not mathematics: its dollar sign is literal.
CURRENCY = re.compile(r"\$\d[\d,]*(?:\.\d+)?")
TICKER = re.compile(r"\$[A-Z][A-Z0-9_]{2,}")
# A quoted span is verbatim evidence: it keeps its own spelling, so the
# scanner does not ask for it to be rewritten.
QUOTED = re.compile(r"'[^'\n]*'|\u2018[^\u2019\n]*\u2019|\u201c[^\u201d\n]*\u201d")
DOUBLE_QUESTION = re.compile(r"(?<=\w)\?\?|\?\?(?=\w)")
CONTROL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")
TEX_ENV = re.compile(r"\\(begin|end)\{([A-Za-z*]+)\}")
TEXTT = re.compile(r"\\texttt\{[^}]*\}")
TEX_VERB = re.compile(r"\\verb\|([^|]*)\|")

# Findings that break a builder, a renderer or a parser.
STRUCTURAL = {"unclosed-fence", "unbalanced-tex-env", "invalid-character",
               "replacement-char"}
PROSE = {"ascii-Erdos", "ascii-operator", "odd-dollar", "double-question"}

# Why a file may hold prose findings.  The reason is recorded in the baseline
# so that a reader of the baseline knows the debt is deliberate.
REASONS = [
    ("research_notes/Erdős 142 Opus research dossier/",
     "the frozen historical dossier of another seat; AGENTS rule 7 forbids rewriting it"),
    ("research_notes/", "research notes of another seat; cite, do not rewrite"),
    ("tsotchke/", "vendored third-party tree"),
    ("seats/", "the evidence log of another seat"),
    ("grok-dossier/", "the lane files of another seat"),
    ("neon4-dossier/", "the lane files of another seat"),
    ("mcode-lab/", "the probe notes of this seat"),
    ("google-ai-search/", "the search dump of another lane"),
    ("CLAIMS.md", "generated mirror of register rows that quote source text verbatim"),
    ("AUDIT_DOC_MAP.md", "generated index of the document titles"),
    ("docs/ERRATA.md", "generated mirror of errata rows that quote source text verbatim"),
    ("LEAN_WILLS.md", "generated ledger whose rows quote register text verbatim"),
]


def reason_for(path: str) -> str:
    for prefix, reason in REASONS:
        if path == prefix or path.startswith(prefix):
            return reason
    return "prose debt in a file this seat has not rewritten yet"


def tracked_files() -> list[Path]:
    """Every tracked Markdown and TeX file in the repository."""
    out = subprocess.run(["git", "ls-files", "-z"], cwd=str(ROOT),
                         capture_output=True, check=False)
    paths = []
    for raw in out.stdout.split(b"\x00"):
        if not raw:
            continue
        rel = raw.decode("utf-8", "replace")
        if not rel.endswith((".md", ".tex")):
            continue
        if rel.startswith((".lake/", "node_modules/", "_site/", "site/_site/")):
            continue
        path = ROOT / rel
        if path.is_file():
            paths.append(path)
    return paths


def blank(text):
    return re.sub(r"[^\n]+", lambda m: " " * len(m[0]), text)


def mask(pattern, text):
    return pattern.sub(lambda m: blank(m[0]), text)


def mask_blocks(text, tex):
    """Keep newlines fixed so source locations survive multiline masking."""
    if tex:
        return mask(re.compile(r"(?<!\\)%[^\n]*"), text)
    lines = text.split("\n")
    marker = ""
    indented = False
    previous_blank = True
    for index, line in enumerate(lines):
        fence = FENCE.match(line)
        if marker:
            if (fence and fence[1][0] == marker[0] and len(fence[1]) >= len(marker)
                    and not fence[2].strip()):
                marker = ""
            lines[index] = ""
        elif fence:
            marker = fence[1]
            lines[index] = ""
        elif (previous_blank or indented) and line.startswith(("    ", "\t")):
            lines[index] = ""
            indented = True
        elif line.strip():
            indented = False
        previous_blank = not line.strip()
    return "\n".join(lines)


def mask_destinations(text):
    # Link labels remain prose. Destinations may have balanced parentheses.
    start = 0
    pieces = []
    for opener in re.finditer(r"\]\(", text):
        if opener.start() < start:
            continue
        i, depth = opener.end(), 1
        while i < len(text) and depth and text[i] != "\n":
            if text[i] == "\\":
                i += 1
            elif text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
            i += 1
        if depth == 0:
            pieces.extend((text[start:opener.end()], blank(text[opener.end():i])))
            start = i
    pieces.append(text[start:])
    return "".join(pieces)


def _fence_balance(text):
    """The line number of a code fence that never closes, if any."""
    marker = ""
    start = 0
    for number, line in enumerate(text.split("\n"), 1):
        fence = FENCE.match(line)
        if marker:
            if (fence and fence[1][0] == marker[0] and len(fence[1]) >= len(marker)
                    and not fence[2].strip()):
                marker = ""
        elif fence:
            marker = fence[1]
            start = number
    return start if marker else 0


def _tex_environment_balance(text):
    """Environments opened and never closed, as (name, line) pairs."""
    problems = []
    stack = []
    for number, line in enumerate(text.split("\n"), 1):
        line = re.sub(r"(?<!\\)%[^\n]*", "", line)
        for match in TEX_ENV.finditer(line):
            if match.group(1) == "begin":
                stack.append((match.group(2), number))
            else:
                name = match.group(2)
                if stack and stack[-1][0] == name:
                    stack.pop()
                elif any(entry[0] == name for entry in stack):
                    while stack and stack[-1][0] != name:
                        problems.append(stack.pop())
                    if stack:
                        stack.pop()
    problems.extend(stack)
    return problems


def lint(text, tex=False):
    """Yield (line, kind, snippet) for every finding in one document."""
    prose = mask_blocks(text, tex)
    prose = mask(COMMENT, prose)
    prose = mask(MATHML, prose)
    if not tex:
        prose = mask(GITHUB_MATH, prose)
        # Markdown code spans can cross a line break within the same paragraph.
        prose = "\n\n".join(mask(CODE_SPAN, paragraph) for paragraph in prose.split("\n\n"))
        prose = mask_destinations(prose)
        # A quoted source statement is evidence, not prose to rewrite.
        prose = mask(QUOTED, prose)
    prose = mask(TEX_BLOCK, prose)
    if tex:
        # texttt and verb carry identifiers and file names, not prose.
        prose = mask(TEXTT, prose)
        prose = mask(TEX_VERB, prose)
    prose = mask(DISPLAY, prose)
    prose = "\n\n".join(mask(INLINE_MATH, paragraph) for paragraph in prose.split("\n\n"))
    prose = mask(URL_OR_PATH, prose)
    original = text.splitlines()
    for number, line in enumerate(prose.splitlines(), 1):
        line = re.sub(r"\\[\\$]", " ", line)
        line = TICKER.sub(" ", line)
        line = CURRENCY.sub(" ", line)
        checks = (
            ("replacement-char", "\ufffd" in line),
            ("double-question", DOUBLE_QUESTION.search(line)),
            ("ascii-Erdos", ASCII_NAME.search(line)),
            ("ascii-operator", ASCII_OPERATOR.search(line)),
            ("odd-dollar", line.count("$") % 2),
        )
        for kind, hit in checks:
            if hit:
                yield number, kind, original[number - 1].strip()[:120]
    # Structural findings are decided on the raw source, because masking is
    # what makes the prose counts trustworthy.
    unclosed = _fence_balance(text)
    if unclosed and not tex:
        yield unclosed, "unclosed-fence", original[unclosed - 1].strip()[:120]
    for name, number in _tex_environment_balance(text):
        yield number, "unbalanced-tex-env", "\\%s{%s}" % ("begin" if name else "end", name)
    for number, line in enumerate(original, 1):
        if CONTROL.search(line):
            yield number, "invalid-character", line.strip()[:120]


def scan() -> list:
    findings = []
    for path in tracked_files():
        try:
            source = path.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            findings.append((path, 1, "invalid-character",
                             "invalid byte at offset %d" % error.start))
            continue
        findings.extend((path, *item) for item in lint(source, tex=path.suffix == ".tex"))
    return findings


def prose_counts(findings) -> dict:
    counts = {}
    for path, _, kind, _ in findings:
        if kind not in PROSE:
            continue
        rel = path.relative_to(ROOT).as_posix()
        bucket = counts.setdefault(rel, {})
        bucket[kind] = bucket.get(kind, 0) + 1
    return counts


def load_baseline() -> dict:
    if not BASELINE.is_file():
        return {"note": "", "files": {}}
    return json.loads(BASELINE.read_text(encoding="utf-8"))


def write_baseline(counts) -> None:
    files = {}
    for rel in sorted(counts):
        files[rel] = {"reason": reason_for(rel), "counts": dict(sorted(counts[rel].items()))}
    payload = {
        "note": ("Prose findings tolerated in this repository, by file and kind. A file that is "
                 "not listed fails the lint check, and a listed file whose counts change also "
                 "fails, so this baseline shrinks only when the prose is fixed deliberately."),
        "files": files,
    }
    BASELINE.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n",
                        encoding="utf-8", newline="\n")


def baseline_failures(counts, baseline) -> list:
    """Files whose prose differs from the recorded baseline."""
    problems = []
    recorded = baseline.get("files", {})
    for rel in sorted(set(counts) | set(recorded)):
        want = recorded.get(rel, {}).get("counts", {})
        have = counts.get(rel, {})
        if rel not in recorded and have:
            problems.append("%s: %d unrecorded prose finding(s): %s"
                            % (rel, sum(have.values()), ", ".join(sorted(have))))
        elif rel in recorded and want != have:
            problems.append("%s: baseline %s, now %s"
                            % (rel, json.dumps(want, sort_keys=True),
                               json.dumps(have, sort_keys=True)))
    return problems


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true",
                        help="exit 1 on a structural error or a prose finding beyond the baseline")
    parser.add_argument("--update-baseline", action="store_true",
                        help="rewrite scripts/lint_baseline.json from the current findings")
    args = parser.parse_args()

    findings = scan()
    counts = prose_counts(findings)
    structural = [f for f in findings if f[2] in STRUCTURAL]
    print(json.dumps({"files": len(tracked_files()), "total": len(findings),
                      "structural": len(structural),
                      "prose_files": len(counts),
                      "by_kind": dict(Counter(kind for _, _, kind, _ in findings))}, indent=2))
    for path, n, kind, snippet in findings:
        print("%s:%d\t%s\t%s" % (path.relative_to(ROOT).as_posix(), n, kind, snippet))

    if args.update_baseline:
        write_baseline(counts)
        print("wrote %s (%d file(s))" % (BASELINE.relative_to(ROOT).as_posix(), len(counts)))
        return 0

    if structural:
        print("LINT FAILED: %d structural error(s) that break a builder or a renderer."
              % len(structural))
        return 1

    problems = baseline_failures(counts, load_baseline())
    if problems and args.check:
        print("LINT FAILED: %d prose file(s) differ from the recorded baseline:" % len(problems))
        for problem in problems[:40]:
            print("  " + problem)
        print("Fix the prose, or record it deliberately with --update-baseline.")
        return 1
    if problems:
        print("LINT: %d prose file(s) differ from the recorded baseline." % len(problems))
    else:
        print("LINT: no structural errors; prose matches the recorded baseline.")
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main())
