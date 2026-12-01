#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the five-paper series against the Git blobs at its recorded source commit."""
import argparse
import fnmatch
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

from appendix import ITEMS


ROOT = Path(__file__).resolve().parents[3]
SUITE = Path(os.environ.get("E142_STAGED_SUITE", ROOT / "papers/suite"))
HEADING = "# Appendix A. Artifact digests"
BUILD_COMMIT = re.compile(r"\bbuild\s+commit\s+`([^`\n]+)`", re.I)
APPENDIX_COMMIT = re.compile(r"\bGit\s+blob\s+bytes\s+at\s+source\s+commit\s+`([^`\n]+)`", re.I)
PDF_PAIR = re.compile(r"\s*(.*?)\s+([0-9a-f](?:\s*[0-9a-f]){63})(?=\s|$)", re.S)
PDF_BUILD_COMMIT = re.compile(r"build\s*commit\s*([0-9a-f]{7,64})(?![0-9a-f])", re.I)
PDF_APPENDIX_COMMIT = re.compile(r"Git\s*blob\s*bytes\s*at\s*source\s*commit\s*([0-9a-f]{7,64})(?![0-9a-f])", re.I)
WRAPPED_WORD = re.compile(r"(?<=[A-Za-z])[-\u00ad][ \t]*\n[ \t]*(?=[A-Za-z])")


def appendix_lines(text):
    lines = text.splitlines()
    start = next((i for i, line in enumerate(lines)
                  if line in (HEADING, HEADING + " {.unnumbered}")), None)
    if start is None:
        raise ValueError("missing Appendix A heading")
    end = next((i for i in range(start + 1, len(lines)) if lines[i].startswith("# ")), len(lines))
    return lines[start + 1:end]


def digest_rows(text):
    lines = appendix_lines(text)
    rows = {}
    for i, line in enumerate(lines):
        if not line.startswith("- "):
            continue
        # Pandoc can serialize a hard break as two spaces or a final backslash.
        path = re.fullmatch(r"- `([^`]+)`(?: *|\\)", line)
        digest = re.fullmatch(r" +`([0-9a-f]{64})` *", lines[i + 1]) if i + 1 < len(lines) else None
        if not path or not digest:
            raise ValueError(f"malformed digest entry on appendix line {i + 1}")
        if path[1] in rows:
            raise ValueError(f"duplicate entry for {path[1]}")
        rows[path[1]] = digest[1]
    if not rows:
        raise ValueError("empty digest list")
    return rows


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def resolve_commit(ref):
    return git("rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()


def blob_hashes(object_ids):
    """Hash each pinned Git object once, even when several papers cite it."""
    digests = {}
    with subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        with proc.stdin as requests, proc.stdout as stream:
            for oid in sorted(object_ids):
                requests.write(oid + b"\n")
                requests.flush()
                header = stream.readline().split()
                if len(header) != 3 or header[:2] != [oid, b"blob"] or not header[2].isdigit():
                    raise ValueError(f"Missing or invalid Git blob {oid.decode()}: {header!r}")
                remaining = int(header[2])
                digest = hashlib.sha256()
                while remaining:
                    chunk = stream.read(min(remaining, 128 * 1024))
                    if not chunk:
                        raise ValueError(f"Truncated Git blob {oid.decode()}")
                    digest.update(chunk)
                    remaining -= len(chunk)
                if stream.read(1) != b"\n":
                    raise ValueError(f"Invalid Git batch terminator for {oid.decode()}")
                digests[oid] = digest.hexdigest()
        if proc.wait():
            raise ValueError("Git failed while reading appendix blobs")
    return digests


def printed_build_commit(pages, refs, paper):
    missing = set(refs)
    if missing:
        for page in pages:
            prose = WRAPPED_WORD.sub("", page.extract_text() or "")
            missing.difference_update(PDF_BUILD_COMMIT.findall(prose))
            if not missing:
                return
        raise ValueError(f"{paper}: PDF lacks declared build commit {sorted(missing)}")


def printed_digest_pairs(pages, rows, paper, refs):
    """Check the paired paths and hashes after the printed appendix heading."""
    parts = []
    for i in range(len(pages) - 1, -1, -1):
        lines = (pages[i].extract_text() or "").splitlines()
        if lines and lines[-1].strip() == str(i + 1):
            lines.pop()
        if lines and lines[0].startswith("Apache-2.0 Erdős #142 Atlas paper series"):
            lines.pop(0)
        start = next((n for n, line in enumerate(lines)
                      if line.strip().casefold() == HEADING[2:].casefold()), None)
        parts.append("\n".join(lines if start is None else lines[start + 1:]))
        if start is not None:
            break
    else:
        raise ValueError(f"{paper}: PDF lacks the artifact appendix heading")
    appendix = "\n".join(reversed(parts))
    if set(refs) - set(PDF_APPENDIX_COMMIT.findall(WRAPPED_WORD.sub("", appendix))):
        raise ValueError(f"{paper}: PDF appendix lacks its declared source commit")
    printed = {}
    for entry in appendix.split("•")[1:]:
        match = PDF_PAIR.match(entry)
        if match:
            # Line wrapping can divide a path or its hash across physical lines.
            path = re.sub(r"[ \t]*\n[ \t]*", "", match[1]).strip()
            if path in printed:
                raise ValueError(f"{paper}: duplicate printed digest for {path}")
            printed[path] = "".join(match[2].split())
    for path, digest in rows.items():
        if printed.get(path) != digest:
            raise ValueError(f"{paper}: PDF lacks the printed path and digest for {path}")
    if printed.keys() - rows.keys():
        raise ValueError(f"{paper}: unexpected PDF artifact paths: {sorted(printed.keys() - rows.keys())}")


def publication_commit(volumes, sources):
    declarations = {}
    for paper, text in volumes.items():
        refs = BUILD_COMMIT.findall(text)
        if paper in sources:
            refs += APPENDIX_COMMIT.findall("\n".join(appendix_lines(text)))
        for ref in refs:
            declarations.setdefault(ref, set()).add(paper)
    if not declarations:
        raise ValueError("No build or appendix source commit is declared in the published volumes")
    for paper, source in sources.items():
        for ref in APPENDIX_COMMIT.findall("\n".join(appendix_lines(source))):
            declarations.setdefault(ref, set()).add(paper + " source appendix")
    by_commit = {}
    for ref, locations in declarations.items():
        if not re.fullmatch(r"[0-9a-fA-F]{7,64}", ref):
            raise ValueError(f"Invalid declared commit {ref!r} in {', '.join(sorted(locations))}")
        by_commit.setdefault(resolve_commit(ref), set()).update(locations)
    if len(by_commit) != 1:
        detail = "; ".join(f"{sha} in {', '.join(sorted(locations))}"
                           for sha, locations in sorted(by_commit.items()))
        raise ValueError("Conflicting publication source commits: " + detail)
    return next(iter(by_commit))


def verify(source_ref, check_pdf):
    markdowns = {}
    for number in range(1, 6):
        markdown, = SUITE.glob(f"E142-P{number}-*.md")
        markdowns[f"p{number}"] = markdown
    volumes = {paper: path.read_text(encoding="utf-8") for paper, path in markdowns.items()}
    sources = {paper: (SUITE / paper / "src/90_appendix.md").read_text(encoding="utf-8")
               for paper in markdowns if paper != "p3"}
    declared = publication_commit(volumes, sources)
    commit = resolve_commit(source_ref) if source_ref is not None else declared
    print(f"Source commit {commit}")
    tracked = {}
    for record in git("ls-tree", "-rz", commit).split(b"\0"):
        if record:
            metadata, path = record.split(b"\t", 1)
            tracked[path.decode("utf-8")] = metadata.split()[2]
    if check_pdf:
        from pypdf import PdfReader
        page_counts = json.loads((SUITE / "generated/pages.json").read_bytes())
    by_paper = {}
    for paper, source in sources.items():
        rows = digest_rows(volumes[paper])
        expected = set()
        for _, patterns in ITEMS[paper]:
            for pattern in patterns:
                matches = [path for path in tracked if fnmatch.fnmatchcase(path, pattern)]
                if not matches:
                    raise ValueError(f"{paper}: no source artifact matches {pattern}")
                expected.update(matches)
        if expected != rows.keys():
            raise ValueError(f"{paper}: appendix membership differs from the declared artifact list "
                             f"(missing {sorted(expected - rows.keys())}, extra {sorted(rows.keys() - expected)})")
        if digest_rows(source) != rows:
            raise ValueError(f"{paper}: source appendix differs from the published Markdown")
        by_paper[paper] = rows

    hashes = blob_hashes({tracked[path] for rows in by_paper.values() for path in rows})
    mismatches = []
    total = 0
    for paper, markdown in markdowns.items():
        rows = by_paper.get(paper, {})  # The navigator has no artifact appendix.
        for path, digest in rows.items():
            if hashes[tracked[path]] != digest:
                mismatches.append(f"{paper}: {path}")
        total += len(rows)
        if check_pdf:
            pdf = PdfReader(markdown.with_suffix(".pdf"))
            if len(pdf.pages) != page_counts[paper]:
                raise ValueError(f"{paper}: PDF page count differs from generated/pages.json")
            printed_build_commit(pdf.pages, BUILD_COMMIT.findall(volumes[paper]), paper)
            if rows:
                refs = APPENDIX_COMMIT.findall("\n".join(appendix_lines(volumes[paper])))
                printed_digest_pairs(pdf.pages, rows, paper, refs)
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
    try:
        sys.exit(verify(args.source_ref, args.pdf))
    except (ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Appendix verification failed: {exc}\n")
