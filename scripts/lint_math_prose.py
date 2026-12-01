"""Report typography issues in atlas prose. The command is informational."""
from __future__ import annotations

import json
import re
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
    r"|(?<!\w)(?:[\w.-]+/)+[\w./-]+"
)
ASCII_OPERATOR = re.compile(r"<=|>=|->")
ASCII_NAME = re.compile(r"\bErdos\b")
CURRENCY = re.compile(r"\$\d+(?:,\d{3})*(?:\.\d+)?(?=$|[\s.,;:!?)\]])")


def files():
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
    if not tex:
        prose = mask(GITHUB_MATH, prose)
        # Markdown code spans can cross a line break within the same paragraph.
        prose = "\n\n".join(mask(CODE_SPAN, paragraph) for paragraph in prose.split("\n\n"))
        prose = mask_destinations(prose)
    prose = mask(TEX_BLOCK, prose)
    prose = mask(DISPLAY, prose)
    prose = "\n\n".join(mask(INLINE_MATH, paragraph) for paragraph in prose.split("\n\n"))
    prose = mask(URL_OR_PATH, prose)
    original = text.splitlines()
    for number, line in enumerate(prose.splitlines(), 1):
        line = re.sub(r"\\[\\$]", " ", line)
        line = CURRENCY.sub(" ", line)
        checks = (
            ("replacement-char", "\ufffd" in line),
            ("double-question", "??" in line),
            ("ascii-Erdos", ASCII_NAME.search(line)),
            ("ascii-operator", ASCII_OPERATOR.search(line)),
            ("odd-dollar", line.count("$") % 2),
        )
        for kind, hit in checks:
            if hit:
                yield number, kind, original[number - 1].strip()[:120]


def main():
    findings = []
    scanned = 0
    for path in files():
        scanned += 1
        try:
            source = path.read_text(encoding="utf-8")
        except UnicodeDecodeError as error:
            findings.append((path, 1, "invalid-utf8", f"invalid byte at offset {error.start}"))
            continue
        findings.extend((path, *item) for item in lint(source, tex=path.suffix == ".tex"))
    counts = Counter(kind for _, _, kind, _ in findings)
    print(json.dumps({"files": scanned, "total": len(findings), "by_kind": counts}, indent=2))
    for path, n, kind, snippet in findings:
        print(f"{path.relative_to(ROOT)}:{n}\t{kind}\t{snippet}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
