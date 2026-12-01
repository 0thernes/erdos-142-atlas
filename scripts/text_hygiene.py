#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Report-only text hygiene scan of every tracked text file (standard library only).

Checks, per tracked file that decodes as text:

  mojibake          UTF-8 text decoded once as cp1252/Latin-1 (for example "e-acute" shown as
                    U+00C3 U+00A9, or an em dash shown as U+00E2 U+20AC U+201D)
  replacement-char  U+FFFD, a byte sequence lost in an earlier decode
  not-utf8          bytes that do not decode as UTF-8
  bom               a leading U+FEFF
  mixed-eol         both CRLF and bare LF line endings in one file
  crlf              CRLF only, although .gitattributes asks for LF
  table-trailing-ws a Markdown table row ending in spaces or tabs
  broken-link       a relative Markdown link (inline, reference or <img src>) to a path that is
                    not in the tree; fragments and URL-escapes are handled
  local-path        an absolute workstation path (C:\\Users\\..., /home/<name>/, /Users/<name>/)
  email             an e-mail address outside licensing, citation and policy files
  secret-shape      a token shaped like a cloud or forge credential (the value is masked)
  glyph-mix         a Markdown file whose prose uses both ASCII and Unicode forms of one
                    operator (<= and ≤, >= and ≥, -> and →)

Nothing is rewritten. Exit status 0 unless --check is given and a selected class has hits.

Usage:
  python -B scripts/text_hygiene.py                         # summary plus every hit
  python -B scripts/text_hygiene.py --tsv out.tsv           # machine-readable hits
  python -B scripts/text_hygiene.py --only broken-link --paths README.md docs
  python -B scripts/text_hygiene.py --check --only mojibake,replacement-char
"""
from __future__ import annotations

import argparse
import os
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]

# A UTF-8 continuation byte (0x80-0xBF) as cp1252 or Latin-1 decodes it.
_CONT = ("\u0080-\u00bf\u20ac\u201a\u0192\u201e\u2026\u2020\u2021\u02c6\u2030\u0160\u2039"
         "\u0152\u017d\u2018\u2019\u201c\u201d\u2022\u2013\u2014\u02dc\u2122\u0161\u203a\u0153\u017e\u0178")
_CONT_NO_NBSP = _CONT.replace("\u0080-\u00bf", "\u0080-\u009f\u00a1-\u00bf")
# UTF-8 text decoded once as cp1252: a lead byte (Â-ß two-byte, à-ï three-byte) read as a
# Latin-1 letter, followed by its continuation byte(s) read as punctuation or letters.
MOJIBAKE = re.compile(
    "Â[\u00a0-\u00bf]"
    f"|[\u00c3-\u00d6\u00d8-\u00df][{_CONT_NO_NBSP}]"  # U+00D7 (multiplication sign) is a real operator

    f"|[\u00e0-\u00ef][{_CONT}][{_CONT}]"
)
LOCAL_PATH = re.compile(
    r"(?<![\w\\])[A-Za-z]:(?:[\\/]+Users[\\/]+[^\\/\s`'\"]+|\\{1,2}(?:[^\\\s|`'\"<>]+\\{1,2})+)"
    r"|(?<![\w.])/home/(?!runner/)[a-z_][\w.-]*/|(?<![\w.])/Users/[A-Za-z][\w.-]*/"
)
EMAIL = re.compile(r"(?<![\w.+-])[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}(?![\w.-]*@)")
EMAIL_OK = re.compile(r"noreply|no-reply|example\.(?:com|org)|\.invalid$|users\.noreply\.github\.com|@anthropic\.com$|^git@", re.I)
EMAIL_FILES = {"CITATION.cff", "LICENSE", "NOTICE", "CODE_OF_CONDUCT.md", "SECURITY.md", "SUPPORT.md",
               "THIRD_PARTY_NOTICES.md", "REUSE.toml", "CONTRIBUTING.md"}
SECRETS = [
    ("aws-access-key", re.compile(r"\b(?:AKIA|ASIA)[0-9A-Z]{16}\b")),
    ("github-token", re.compile(r"\b(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{36}\b|\bgithub_pat_[A-Za-z0-9_]{60,}")),
    ("openai-style-key", re.compile(r"\bsk-(?:proj-|ant-)?[A-Za-z0-9_-]{32,}")),
    ("slack-token", re.compile(r"\bxox[abprs]-[A-Za-z0-9-]{10,}")),
    ("google-api-key", re.compile(r"\bAIza[0-9A-Za-z_-]{35}\b")),
    ("private-key", re.compile(r"-----BEGIN (?:RSA |EC |DSA |OPENSSH |PGP )?PRIVATE KEY-----")),
]
SECRET_ALLOW = re.compile(r"AKIACX8A{15}|AKIA<redacted>|AKIA0{16}")
INLINE_LINK = re.compile(r"!?\[(?:[^\[\]]|\[[^\]]*\])*\]\(\s*(<[^>\n]*>|[^)\s]+(?:\([^)\s]*\)[^)\s]*)*)(?:\s+(?:\"[^\"]*\"|'[^']*'))?\s*\)")
REF_DEF = re.compile(r"^ {0,3}\[[^\]]+\]:\s*(<[^>]*>|\S+)")
HTML_REF = re.compile(r"""<(?:img|a|source)\b[^>]*?\b(?:src|href)\s*=\s*["']([^"']+)["']""", re.I)
SCHEME = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})")
CODE_SPAN = re.compile(r"(`+)(?!`).*?(?<!`)\1(?!`)")
MATH = re.compile(r"\$\$.*?\$\$|(?<![\\$])\$(?!\s)[^$\n]+?(?<!\s)\$")
GLYPH_PAIRS = [("<=", "≤"), (">=", "≥"), ("->", "→")]
BINARY_EXT = {".png", ".jpg", ".jpeg", ".gif", ".pdf", ".zip", ".gz", ".xlsx", ".docx", ".pptx", ".ico",
              ".woff", ".woff2", ".ttf", ".otf", ".olean", ".ilean", ".exe", ".bin", ".npz", ".npy"}
# Third-party snapshots keep their upstream relative links (REUSE.toml LicenseRef-Third-Party).
VENDORED = ("tsotchke/readmes/", "opus-dossier/sources/", "opus-dossier/round2/sources/")
CLASSES = ["mojibake", "replacement-char", "not-utf8", "bom", "mixed-eol", "crlf", "table-trailing-ws",
           "broken-link", "local-path", "email", "secret-shape", "glyph-mix"]


def tracked(paths: list[str] | None) -> list[str]:
    cmd = ["git", "ls-files", "-z", "--deduplicate"]
    if paths:
        cmd += ["--", *paths]
    out = subprocess.run(cmd, cwd=ROOT, capture_output=True, check=True).stdout
    return sorted(os.fsdecode(p) for p in out.split(b"\0") if p)


def prose_lines(text: str):
    """Yield (line number, line) outside fenced code blocks, with code spans blanked."""
    fence = ""
    for n, line in enumerate(text.split("\n"), 1):
        m = FENCE.match(line)
        if fence:
            if m and m.group(1)[0] == fence[0] and len(m.group(1)) >= len(fence):
                fence = ""
            continue
        if m:
            fence = m.group(1)
            continue
        yield n, CODE_SPAN.sub(lambda s: " " * len(s.group(0)), line)


def link_target_ok(rel: str, target: str, tree: set[str], dirs: set[str]) -> bool:
    if target.startswith("<") and target.endswith(">"):
        target = target[1:-1]
    target = target.strip()
    if not target or target.startswith("#") or SCHEME.match(target) or target.startswith("//"):
        return True
    if "{{" in target or "{%" in target:
        return True  # template placeholder
    path = unquote(target.split("#", 1)[0].split("?", 1)[0])
    if not path:
        return True
    base = Path(rel).parent
    joined = os.path.normpath((base / path).as_posix() if not path.startswith("/") else path.lstrip("/"))
    joined = joined.replace(os.sep, "/")
    if joined.startswith(".."):
        return False
    return joined in tree or joined.rstrip("/") in dirs or joined == "."


def scan(paths: list[str] | None, only: set[str], vendored: bool = False):
    files = tracked(paths)
    tree = set(tracked(None)) if paths else set(files)
    dirs = {str(Path(f).parent.as_posix()) for f in tree}
    for d in list(dirs):
        parts = d.split("/")
        for i in range(1, len(parts)):
            dirs.add("/".join(parts[:i]))
    hits: list[tuple[str, str, int, str]] = []

    def add(cls, rel, n, detail):
        if not only or cls in only:
            hits.append((cls, rel, n, detail.replace("\t", " ")[:160]))

    for rel in files:
        p = ROOT / rel
        if p.suffix.lower() in BINARY_EXT or not p.is_file():
            continue
        raw = p.read_bytes()
        if b"\0" in raw[:8192]:
            continue
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError as exc:
            add("not-utf8", rel, raw[:exc.start].count(b"\n") + 1, f"byte 0x{raw[exc.start]:02x} at offset {exc.start}")
            text = raw.decode("utf-8", errors="replace")
        if text.startswith("\ufeff"):
            add("bom", rel, 1, "leading U+FEFF")
        crlf = raw.count(b"\r\n")
        lf = raw.count(b"\n") - crlf
        if crlf and lf:
            add("mixed-eol", rel, 0, f"{crlf} CRLF and {lf} LF line endings")
        elif crlf:
            add("crlf", rel, 0, f"{crlf} CRLF line endings")
        is_md = p.suffix.lower() in (".md", ".markdown")
        name = Path(rel).name
        for n, line in enumerate(text.split("\n"), 1):
            line = line.rstrip("\r")
            for m in MOJIBAKE.finditer(line):
                add("mojibake", rel, n, line[max(0, m.start() - 25):m.end() + 25].strip())
            if "\ufffd" in line and not (p.suffix == ".py" and re.search("[\"']\ufffd[\"']", line)):
                # A quoted U+FFFD in Python source is a detector looking for lost bytes, not damage.
                add("replacement-char", rel, n, line.strip()[:120])
            if is_md and line.lstrip().startswith("|") and line != line.rstrip(" \t"):
                add("table-trailing-ws", rel, n, repr(line[-12:]))
            for m in LOCAL_PATH.finditer(line):
                add("local-path", rel, n, m.group(0))
            if name not in EMAIL_FILES:
                for m in EMAIL.finditer(line):
                    addr = m.group(0)
                    if not EMAIL_OK.search(addr) and not re.search(r"\.(?:png|jpg|svg|pdf|py)$", addr):
                        add("email", rel, n, addr)
            for label, rx in SECRETS:
                for m in rx.finditer(line):
                    if not SECRET_ALLOW.search(m.group(0)):
                        token = m.group(0)
                        add("secret-shape", rel, n, f"{label}: {token[:4]}...{len(token)} chars")
        if is_md:
            check_links = vendored or not rel.startswith(VENDORED)
            seen = Counter()
            for n, line in prose_lines(text):
                for regex, group in ((INLINE_LINK, 1), (REF_DEF, 1), (HTML_REF, 1)) if check_links else ():
                    for m in regex.finditer(line):
                        target = m.group(group)
                        if not link_target_ok(rel, target, tree, dirs):
                            add("broken-link", rel, n, target)
                plain = MATH.sub(" ", line)
                plain = re.sub(r"<!--.*?-->|https?://\S+|<[^>]+>", " ", plain)
                for ascii_op, uni in GLYPH_PAIRS:
                    if re.search(r"(?<![<>=!-])" + re.escape(ascii_op) + r"(?![<>=])", plain):
                        seen[ascii_op] += 1
                    if uni in plain:
                        seen[uni] += 1
            for ascii_op, uni in GLYPH_PAIRS:
                if seen[ascii_op] and seen[uni]:
                    add("glyph-mix", rel, 0, f"{ascii_op} x{seen[ascii_op]} and {uni} x{seen[uni]} in prose")
    return hits


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--paths", nargs="*", help="limit to these tracked paths (git pathspecs)")
    ap.add_argument("--only", default="", help="comma-separated classes: " + ",".join(CLASSES))
    ap.add_argument("--tsv", help="write every hit to this TSV file")
    ap.add_argument("--quiet", action="store_true", help="print the summary only")
    ap.add_argument("--include-vendored", action="store_true",
                    help="also check relative links inside vendored third-party snapshots")
    ap.add_argument("--check", action="store_true", help="exit 1 if a selected class has hits")
    args = ap.parse_args(argv)
    only = {c for c in args.only.split(",") if c}
    unknown = only - set(CLASSES)
    if unknown:
        ap.error(f"unknown class(es): {', '.join(sorted(unknown))}")
    hits = scan(args.paths, only, args.include_vendored)
    counts = Counter(h[0] for h in hits)
    if args.tsv:
        with open(args.tsv, "w", encoding="utf-8", newline="\n") as fh:
            fh.write("class\tpath\tline\tdetail\n")
            for h in hits:
                fh.write("\t".join(map(str, h)) + "\n")
    if not args.quiet:
        for cls, rel, n, detail in hits:
            print(f"{cls}\t{rel}:{n}\t{detail}")
    print("text hygiene: " + (", ".join(f"{c} {counts[c]}" for c in CLASSES if counts[c]) or "no hits"))
    return 1 if args.check and hits else 0


if __name__ == "__main__":
    sys.exit(main())
