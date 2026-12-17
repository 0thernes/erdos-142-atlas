"""Report Markdown and TeX typography and optionally check the tracked prose baseline."""
from __future__ import annotations

import json
import argparse
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGETS = (
    "ATLAS.md", "HYPOTHESES.md", "MEGA_REPORT.md", "AGENTS.md",
    "papers/suite", "white-paper", "docs", "lean/README.md", "tsotchke/REPO_MAP.md",
)
FENCE = re.compile(r"^ {0,3}(\x60{3,}|~{3,})(.*)$")
COMMENT = re.compile(r"<!--.*?(?:-->|\Z)", re.DOTALL)
TEX_BLOCK = re.compile(
    r"\\begin\{(equation\*?|align(?:at)?\*?|gather\*?|multline\*?|math|displaymath|"
    r"verbatim\*?|lstlisting)\}.*?\\end\{\1\}", re.DOTALL,
)
DISPLAY = re.compile(r"(?<!\\)\$\$.*?(?<!\\)\$\$|\\\[.*?\\\]|\\\(.*?\\\)", re.DOTALL)
MATHML = re.compile(r"<math\b[^>]*>.*?</math\s*>", re.IGNORECASE | re.DOTALL)
GITHUB_MATH = re.compile(r"\$\x60[^\x60]*\x60\$")
CODE_SPAN = re.compile(r"(?<!\x60)(\x60+)(?!\x60).*?(?<!\x60)\1(?!\x60)", re.DOTALL)
INLINE_MATH = re.compile(r"(?<![\\$])\$(?![\s$])(?:\\.|[^\\$])*?(?<!\s)\$(?![\d$])", re.DOTALL)
URL_OR_PATH = re.compile(
    r"https?://[^\s<>]+|(?<!\w)[A-Za-z]:(?P<sep>[\\/])(?:[^\\/:*?\"<>|\n]*(?P=sep))*[^\s\\/<>|]*"
    r"|(?<![\w$])(?:[\w.-]+/)+[\w./-]+"
)
ASCII_OPERATOR = re.compile(r"<=|>=|->")
# A file name or a Lean identifier is not prose: the repository keeps
# Erdos142Patched.lean and Neon4Erdos142.lean as they are, so the spelling
# check applies to prose and never to a name that carries digits or an
# underscore, which is what a file or a module is.
ASCII_NAME = re.compile(r"\bErdos\b(?![\w])(?![0-9])(?![_])")
CURRENCY = re.compile(
    r"\$\d+(?:,\d{3})*(?:\.\d+)?(?:[KMB])?"
    r"(?=$|[\s.,;:!?/)\]\"'”’*_–—-])"
)
BASELINE = ROOT / "scripts" / "lint_baseline.json"
TICKER = re.compile(r"\$[A-Z][A-Z0-9_]{2,}")
# Git's untracked marker appears on its own or after "untracked /" in a table cell.
GIT_STATUS_CELL = re.compile(r"(?<=\|)[ \t]*(?:untracked[ \t]*/[ \t]*)?\?\?[ \t]*(?=\|)", re.I)
QUOTED = re.compile(r"(?<!\w)'[^'\n]*'(?!\w)|\u2018[^\u2019\n]*\u2019|\u201c[^\u201d\n]*\u201d")
CONTROL = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")
TEX_ENV = re.compile(r"\\(begin|end)\{([A-Za-z*]+)\}")
STRUCTURAL = {"unclosed-fence", "unbalanced-tex-env", "invalid-character",
               "replacement-char"}
PROSE = {"ascii-Erdos", "ascii-operator", "odd-dollar", "double-question"}
REASONS = [
    ("research_notes/Erdős 142 Opus research dossier/",
     "archived research dossier"),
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


def files(all_tracked=False):
    if all_tracked:
        names = subprocess.check_output(["git", "ls-files", "--deduplicate", "-z"], cwd=ROOT).split(b"\0")
        for name in names:
            if name:
                path = ROOT / os.fsdecode(name)
                if path.suffix.lower() in (".md", ".tex") and path.is_file():
                    yield path
        return
    for target in TARGETS:
        path = ROOT / target
        if path.is_file():
            yield path
        elif path.is_dir():
            yield from sorted(p for p in path.rglob("*") if p.suffix in (".md", ".tex"))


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


def lint(text, tex=False):
    prose = mask_blocks(text, tex)
    prose = mask(COMMENT, prose)
    prose = mask(MATHML, prose)
    if tex:
        # Preserve typography in identifiers, paths and URLs, including discretionary
        # break macros inside a printed filename. Only the first argument of href is a URL.
        prose = mask_tex_literals(prose)
    if not tex:
        prose = mask(GITHUB_MATH, prose)
        # Markdown code spans can cross a line break within the same paragraph.
        prose = "\n\n".join(mask(CODE_SPAN, paragraph) for paragraph in prose.split("\n\n"))
        prose = mask_destinations(prose)
        prose = mask(QUOTED, prose)
    prose = mask(TEX_BLOCK, prose)
    prose = mask(DISPLAY, prose)
    prose = "\n\n".join(mask(INLINE_MATH, paragraph) for paragraph in prose.split("\n\n"))
    prose = mask(URL_OR_PATH, prose)
    original = text.splitlines()
    for number, line in enumerate(prose.splitlines(), 1):
        line = re.sub(r"\\[\\$]", " ", line)
        line = TICKER.sub(' ', line)
        line = CURRENCY.sub(" ", line)
        checks = (
            ("replacement-char", "\ufffd" in line),
            ("double-question", "??" in GIT_STATUS_CELL.sub(" ", line)),
            ("ascii-Erdos", ASCII_NAME.search(line)),
            ("ascii-operator", ASCII_OPERATOR.search(line)),
            ("odd-dollar", line.count("$") % 2),
        )
        for kind, hit in checks:
            if hit:
                yield number, kind, original[number - 1].strip()[:120]


    if not tex:
        number = _fence_balance(mask(COMMENT, text))
        if number:
            yield number, "unclosed-fence", original[number - 1].strip()[:120]
    else:
        for name, number in _tex_environment_balance(text):
            yield number, "unbalanced-tex-env", name
    for number, line in enumerate(original, 1):
        if CONTROL.search(line):
            yield number, "invalid-character", line.strip()[:120]


def mask_tex_literals(prose):
    chunks = []
    start = 0
    for opener in re.finditer(r"\\(?:texttt|url|path|href)\s*\{", prose):
        if opener.start() < start:
            continue
        end, depth = opener.end(), 1
        while end < len(prose) and depth:
            char = prose[end]
            if char == "\\":
                end += 2
                continue
            if char == "{":
                depth += 1
            elif char == "}":
                depth -= 1
            end += 1
        if depth == 0:
            chunks.extend((prose[start:opener.start()], blank(prose[opener.start():end])))
            start = end
    chunks.append(prose[start:])
    return "".join(chunks)


def reason_for(path: str) -> str:
    for prefix, reason in REASONS:
        if path == prefix or path.startswith(prefix):
            return reason
    return "prose debt in a file this seat has not rewritten yet"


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
    """Report unmatched environment openings and closings with source lines."""
    problems = []
    stack = []
    text = mask(re.compile(r"\\begin\{(verbatim\*?|lstlisting)\}.*?\\end\{\1\}", re.DOTALL), text)
    text = mask(re.compile(r"\\verb\*?([^\w\s])[^\n]*?\1"), text)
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
                else:
                    problems.append(("end{" + name + "}", number))
    problems.extend(stack)
    return problems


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
    old = load_baseline()["files"]
    for rel in sorted(counts):
        reason = old.get(rel, {}).get("reason") or reason_for(rel)
        files[rel] = {"reason": reason, "counts": dict(sorted(counts[rel].items()))}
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


def tracked_files():
    return list(files(True))


def scan():
    return _scan(files(True))


def _scan(paths):
    findings = []
    for path in paths:
        try:
            source = path.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            findings.append((path, 1, "invalid-character", f"invalid byte at offset {error.start}"))
            continue
        findings.extend((path, *item) for item in lint(source, tex=path.suffix == ".tex"))
    return findings


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--all-tracked", action="store_true", help="inspect every tracked Markdown and TeX source, including historical material")
    cli.add_argument("--summary", action="store_true", help="print counts without per-line suggestions")
    cli.add_argument("--check", action="store_true", help="check structure and compare tracked prose against its baseline")
    cli.add_argument("--update-baseline", action="store_true", help="write current prose counts for tracked sources")
    options = cli.parse_args()
    paths = list(files(options.all_tracked or options.check or options.update_baseline))
    scanned = len(paths)
    findings = _scan(paths)
    counts = Counter(kind for _, _, kind, _ in findings)
    print(json.dumps({"files": scanned, "total": len(findings), "by_kind": counts}, indent=2))
    if not options.summary:
        for path, n, kind, snippet in findings:
            print(f"{path.relative_to(ROOT)}:{n}\t{kind}\t{snippet}")
    if options.update_baseline or options.check:
        if any(kind in STRUCTURAL for _, _, kind, _ in findings):
            return 1
        if options.update_baseline:
            write_baseline(prose_counts(findings))
        else:
            errors = baseline_failures(prose_counts(findings), load_baseline())
            for error in errors:
                print(error)
            return int(bool(errors))
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    raise SystemExit(main())
