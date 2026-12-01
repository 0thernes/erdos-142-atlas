#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the five-paper series against the Git blobs at its recorded source commit."""
import argparse
import fnmatch
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

from appendix import ITEMS


ROOT = Path(__file__).resolve().parents[3]
SUITE = ROOT / "papers/suite"
HEADING = "# Appendix A. Artifact digests"


def digest_rows(text):
    lines = text.splitlines()
    start = next((i for i, line in enumerate(lines)
                  if line in (HEADING, HEADING + " {.unnumbered}")), None)
    if start is None:
        raise ValueError("missing Appendix A heading")
    rows = {}
    for i in range(start + 1, len(lines)):
        line = lines[i]
        if line.startswith("# "):
            break
        if not line.startswith("- "):
            continue
        path = re.fullmatch(r"- `([^`]+)` *", line)
        digest = re.fullmatch(r" +`([0-9a-f]{64})` *", lines[i + 1]) if i + 1 < len(lines) else None
        if not path or not digest:
            raise ValueError(f"malformed digest entry on line {i + 1}")
        if path[1] in rows:
            raise ValueError(f"duplicate entry for {path[1]}")
        rows[path[1]] = digest[1]
    if not rows:
        raise ValueError("empty digest list")
    return rows


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def verify(source_ref, check_pdf):
    commit = git("rev-parse", "--verify", "--end-of-options", source_ref + "^{commit}").decode().strip()
    print(f"Source commit {commit}")
    tracked = git("ls-tree", "-rz", "--name-only", commit).decode("utf-8").split("\0")
    if check_pdf:
        from pypdf import PdfReader
        page_counts = json.loads((SUITE / "generated/pages.json").read_bytes())
    mismatches = []
    total = 0
    for number in range(1, 6):
        paper = f"p{number}"
        markdown, = SUITE.glob(f"E142-P{number}-*.md")
        rows = {}
        if number != 3:  # The navigator has no artifact appendix.
            rows = digest_rows(markdown.read_text(encoding="utf-8"))
            expected = set()
            for _, patterns in ITEMS[paper]:
                for pattern in patterns:
                    matches = [path for path in tracked if fnmatch.fnmatchcase(path, pattern)]
                    if not matches:
                        raise ValueError(f"{paper}: no source artifact matches {pattern}")
                    expected.update(matches)
            if expected != set(rows):
                raise ValueError(f"{paper}: appendix membership differs from the declared artifact list "
                                 f"(missing {sorted(expected - set(rows))}, extra {sorted(set(rows) - expected)})")
            source = (SUITE / paper / "src/90_appendix.md").read_text(encoding="utf-8")
            if digest_rows(source) != rows:
                raise ValueError(f"{paper}: source appendix differs from the published Markdown")
            for path, digest in rows.items():
                blob = git("cat-file", "blob", f"{commit}:{path}")
                if hashlib.sha256(blob).hexdigest() != digest:
                    mismatches.append(f"{paper}: {path}")
            total += len(rows)
        if check_pdf:
            pdf = PdfReader(markdown.with_suffix(".pdf"))
            if len(pdf.pages) != page_counts[paper]:
                raise ValueError(f"{paper}: PDF page count differs from generated/pages.json")
            if rows:
                content = "".join("".join((p.extract_text() or "").split()) for p in pdf.pages)
                for path, digest in rows.items():
                    if digest not in content:
                        raise ValueError(f"{paper}: PDF lacks digest for {path}")
        print(f"{paper}: {len(rows)} artifact rows" +
              (f", {len(pdf.pages)} PDF pages" if check_pdf else ""))
    print(f"{total - len(mismatches)}/{total} artifact digests match source Git blobs.")
    for entry in mismatches:
        print(f"Mismatch: {entry}", file=sys.stderr)
    return 1 if mismatches else 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-ref", help="Compare with another commit or tag (default: the suite's recorded build commit).")
    parser.add_argument("--pdf", action="store_true", help="Check PDF page counts and printed digests (requires pypdf).")
    args = parser.parse_args()
    source = args.source_ref or json.loads((SUITE / "generated/facts.json").read_bytes())["facts"]["commit"]
    sys.exit(verify(source, args.pdf))
