#!/usr/bin/env python3
"""Inventory the atlas and validate supported source formats at a reproducible revision."""
from __future__ import annotations

import argparse
import codecs
import csv
import gzip
import hashlib
import io
import json
import lzma
import os
import re
import subprocess
import sys
import tempfile
import tokenize
import tomllib
import warnings
import zipfile
from collections import Counter, defaultdict
from pathlib import Path
from xml.etree import ElementTree

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from lab.dedupe import VALID_CLASSES, VALID_LABELS, VALID_STATUSES

BINARY = {".png", ".jpg", ".jpeg", ".pdf", ".zip", ".gz", ".xz", ".xlsx", ".docx", ".exe", ".olean", ".ico", ".woff", ".ttf"}
TEXT = {".py", ".c", ".cpp", ".rs", ".sh", ".lean", ".tex", ".lua", ".lisp", ".esk", ".dot",
        ".md", ".txt", ".json", ".jsonl", ".toml", ".xml", ".xsd", ".csv", ".tsv", ".yml", ".yaml", ".cff", ".html"}


def git(root, *args, data=None):
    return subprocess.run(["git", *args], cwd=root, input=data, stdout=subprocess.PIPE, check=True).stdout


def git_names(root, *args):
    return {os.fsdecode(name) for name in git(root, *args).split(b"\0") if name}


def reject_nonfinite(token):
    raise ValueError(f"{token} is not a JSON number")


def committed_files(root, revision):
    entries = []
    for item in git(root, "ls-tree", "-rz", revision).split(b"\0"):
        if not item:
            continue
        meta, name = item.split(b"\t", 1)
        mode, kind, oid = meta.split()
        if kind != b"blob":
            raise ValueError(f"Cannot inspect non-blob {os.fsdecode(name)!r}")
        entries.append((os.fsdecode(name), mode, oid))
    # Feed a file descriptor so Git can read identifiers while Python consumes big blobs.
    # Retain a blob only if another path in the tree still needs the same bytes.
    remaining = Counter(oid for _, _, oid in entries)
    repeated = {}
    with tempfile.TemporaryFile() as requests:
        requests.write(b"\n".join(remaining) + b"\n" if remaining else b"")
        requests.seek(0)
        with subprocess.Popen(["git", "cat-file", "--batch"], cwd=root, stdin=requests,
                              stdout=subprocess.PIPE) as batch:
            try:
                for name, mode, oid in entries:
                    remaining[oid] -= 1
                    if oid in repeated:
                        raw = repeated[oid] if remaining[oid] else repeated.pop(oid)
                    else:
                        header = batch.stdout.readline().split()
                        if len(header) != 3 or header[:2] != [oid, b"blob"]:
                            raise ValueError(f"Unexpected Git record for {name}")
                        size = int(header[2])
                        raw = batch.stdout.read(size)
                        if len(raw) != size or batch.stdout.read(1) != b"\n":
                            raise ValueError(f"Incomplete Git batch record for {name}")
                        if remaining[oid]:
                            repeated[oid] = raw
                    yield name, raw, True, ["symlink"] if mode == b"120000" else []
                if batch.wait():
                    raise RuntimeError("git cat-file failed")
            finally:
                # A caller can stop reading before Git finishes writing to its pipe.
                if batch.poll() is None:
                    batch.kill()


def working_files(root):
    tracked = git_names(root, "ls-files", "--cached", "-z")
    visible = tracked | git_names(root, "ls-files", "--others", "--exclude-standard", "-z")
    changed = git_names(root, "diff", "--name-only", "-z", "HEAD")
    for name in sorted(visible):
        path = root / name
        flags = ["modified"] if name in changed else []
        if path.is_symlink():
            yield name, os.fsencode(os.readlink(path)), name in tracked, flags + ["symlink"]
        elif path.is_file():
            yield name, path.read_bytes(), name in tracked, flags
        elif name in tracked:
            yield name, None, True, flags + ["missing"]


def check_xz(raw):
    """Decode each complete XZ stream, discarding the output in bounded chunks."""
    position = 0
    chunk_size = 256 * 1024
    view = memoryview(raw)
    while True:
        decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
        while not decoder.eof:
            chunk = b""
            if decoder.needs_input:
                if position == len(raw):
                    raise ValueError("missing or truncated XZ stream")
                chunk = view[position:position + chunk_size]
                position += len(chunk)
            decoder.decompress(chunk, max_length=chunk_size)
        if not lzma.is_check_supported(decoder.check):
            raise ValueError(f"unsupported XZ integrity check {decoder.check}")
        position -= len(decoder.unused_data)
        # XZ allows groups of four null bytes after any completed stream.
        end = re.compile(b"\x00*").match(raw, position).end()
        if (end - position) % 4:
            raise ValueError("XZ stream padding is not a multiple of four bytes")
        position = end
        if position == len(raw):
            return


def inspect_bytes(name, raw, symlink=False, documents=False):
    """Count physical text lines and exercise parsers without running source code."""
    ext = Path(name).suffix.lower()
    if raw is None:
        return "", "missing", "missing tracked file", 0
    if symlink:
        return os.fsdecode(raw), "link target", "", 0
    text, method, error, tokens = "", "binary", "", 0
    try:
        if documents and ext == ".pdf":
            from pypdf import PdfReader
            from pypdf.errors import PyPdfError
            method = "PDF page tree"
            try:
                pages = PdfReader(io.BytesIO(raw)).pages
                if not len(pages):
                    raise ValueError("empty PDF page tree")
                for page in pages:
                    if page.get("/Type") != "/Page":
                        raise ValueError("non-page object in page tree")
            except PyPdfError as exc:
                raise ValueError(str(exc)) from exc
        elif ext in {".zip", ".xlsx", ".docx"}:
            method = "ZIP CRC"
            with zipfile.ZipFile(io.BytesIO(raw)) as archive:
                if (bad := archive.testzip()) is not None:
                    raise ValueError(f"bad CRC for {bad}")
        elif ext == ".gz":
            method = "gzip CRC"
            with gzip.GzipFile(fileobj=io.BytesIO(raw)) as compressed:
                while compressed.read(1024 * 1024):
                    pass
        elif ext == ".xz":
            method = "XZ stream integrity"
            check_xz(raw)
        elif ext not in BINARY:
            if raw.startswith((codecs.BOM_UTF16_LE, codecs.BOM_UTF16_BE)):
                encoding = "utf-16"
            elif ext == ".py":
                encoding, _ = tokenize.detect_encoding(io.BytesIO(raw).readline)
            elif b"\0" in raw and ext not in TEXT:
                return "", method, "", 0
            else:
                encoding = "utf-8-sig"
            method = "text"
            text = raw.decode(encoding)
            if "\0" in text:
                raise ValueError("NUL in text")
            if ext == ".py":
                method = "Python compile+tokenize"
                # Compile only. Historical sources may contain deprecated string escapes.
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", SyntaxWarning)
                    compile(text, name, "exec", dont_inherit=True)
                tokens = sum(1 for _ in tokenize.generate_tokens(io.StringIO(text).readline))
            elif ext == ".json":
                method = "JSON"
                json.loads(text, parse_constant=reject_nonfinite)
            elif ext == ".jsonl":
                method = "JSON lines"
                for line_n, line in enumerate(text.splitlines(), 1):
                    if line.strip():
                        try:
                            json.loads(line, parse_constant=reject_nonfinite)
                        except ValueError as exc:
                            raise ValueError(f"line {line_n}: {exc}") from exc
            elif ext == ".toml":
                method = "TOML"
                tomllib.loads(text)
            elif documents and ext in {".yml", ".yaml", ".cff"}:
                import yaml
                method = "YAML"
                try:
                    for _ in yaml.load_all(text, Loader=getattr(yaml, "CSafeLoader", yaml.SafeLoader)):
                        pass
                except yaml.YAMLError as exc:
                    raise ValueError(str(exc)) from exc
            elif ext in {".xml", ".xsd"}:
                method = "XML"
                ElementTree.fromstring(raw)
            elif ext in {".csv", ".tsv"}:
                method = "CSV" if ext == ".csv" else "TSV"
                for _ in csv.reader(io.StringIO(text, newline=""), delimiter="," if ext == ".csv" else "\t", strict=True):
                    pass
    except (ValueError, SyntaxError, csv.Error, tokenize.TokenError, zipfile.BadZipFile, lzma.LZMAError,
            OSError, EOFError, ElementTree.ParseError) as exc:
        error = f"{type(exc).__name__}: {exc}".splitlines()[0]
    return text, method, error, tokens


def render(root, ref, out, documents=False):
    revision = git(root, "rev-parse", "--verify", "--end-of-options", (ref or "HEAD")+"^{commit}").decode().strip()
    source = revision if ref else f"working tree based on {revision}"
    files = committed_files(root, revision) if ref else working_files(root)
    csv.field_size_limit(max(csv.field_size_limit(), 16_000_000))
    rows, docs, records = [], [], {}
    for name, raw, tracked, flags in files:
        text, method, error, tokens = inspect_bytes(name, raw, "symlink" in flags, documents)
        ext = Path(name).suffix.lower() or "(none)"
        if method in {"binary", "ZIP CRC", "gzip CRC", "XZ stream integrity", "PDF page tree"}:
            flags.append("binary")
        if not tracked:
            flags.append("untracked")
        if name.startswith("lab/out/") or ext in {".log", ".err"}:
            flags.append("generated")
        if raw is not None and len(raw) > 1_000_000:
            flags.append(">1MB")
        lines = text.splitlines()
        if ext in {".md", ".txt"}:
            first = next((s.strip() for s in lines[:12] if s.strip().startswith("#")), "")
            title = first.lstrip("# ").strip() or next((s.strip() for s in lines[:12] if s.strip()), "")
            docs.append(f"- `{name}` — {title[:180]}")
        if name in {"FINDINGS.tsv", "BOUND_ZOO.csv", "lab/out/dedupe.json"}:
            records[name] = text
        rows.append(dict(path=name, folder=name.split("/")[0] if "/" in name else "(root)", ext=ext,
                         bytes=0 if raw is None else len(raw), lines=len(lines), chars=len(text),
                         sha256="" if raw is None else hashlib.sha256(raw).hexdigest(), tracked="yes" if tracked else "no",
                         flags=";".join(flags), todo=len(re.findall(r"\b(?:TODO|FIXME|XXX)\b", text, re.I)),
                         sorry=sum("sorry" in s.lower() for s in lines), check=method, python_tokens=tokens,
                         replacement_chars=text.count("\ufffd"), diagnostic=error))
    rows.sort(key=lambda row: row["path"])
    if not rows:
        raise ValueError("No paths found")
    out.mkdir(parents=True, exist_ok=True)
    with (out / "AUDIT_INVENTORY.csv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    def write(name, lines):
        (out / name).write_bytes(("\n".join(lines) + "\n").encode("utf-8"))
    write("AUDIT_DOC_MAP.md", ["# Document map", "", f"Source: {source}.", "", *sorted(docs)])
    hashes, folders = defaultdict(list), defaultdict(list)
    for r in rows:
        if r["bytes"] > 1024:
            hashes[r["sha256"]].append(r)
        folders[r["folder"]].append(r)
    duplicates = sorted((g for g in hashes.values() if len(g)>1), key=lambda g: -(len(g)-1)*g[0]["bytes"])
    bad = [r for r in rows if r["diagnostic"]]
    replaced = [r for r in rows if r["replacement_chars"]]
    missing = [r for r in rows if r["check"] == "missing"]
    test_counts = Counter(r["check"] for r in rows)
    findings = list(csv.DictReader(io.StringIO(records["FINDINGS.tsv"]), delimiter="\t"))
    bounds = list(csv.DictReader(io.StringIO(records["BOUND_ZOO.csv"])))
    invalid = sum(r["class"] not in VALID_CLASSES or r["label"] not in VALID_LABELS or r["status"] not in VALID_STATUSES for r in findings)
    invalid += sum(r["label"] not in VALID_LABELS for r in bounds)
    stat = json.loads(records["lab/out/dedupe.json"])["counts"]["schema_violations"]
    paths = {r["path"] for r in rows if r["check"] != "missing"}
    pack = sum(f"white-paper/ERDOS_142_ATLAS.{ext}" in paths for ext in "md html pdf csv json xlsx xml xsd yaml txt".split())
    totals = {k:sum(r[k] for r in rows) for k in ("bytes","lines","chars","python_tokens","todo","sorry","replacement_chars")}
    untracked = sum(r["tracked"] == "no" for r in rows)
    generated = sum("generated" in r["flags"].split(";") and r["tracked"]=="yes" for r in rows)
    report = ["# Repository source audit", "", f"Source: {source}.", "",
              f"**{len(rows):,} paths**, {totals['bytes']:,} bytes, {totals['lines']:,} decoded text lines, "
              f"{totals['python_tokens']:,} Python tokens. {len(bad)} file diagnostics. "
              f"The registers contain {len(findings)} findings and {len(bounds)} bounds.", "",
              "Each row in [the inventory](AUDIT_INVENTORY.csv) names its parser and records the original SHA-256. "
              "Text-only entries received an encoding and line scan. Python was compiled and tokenized without executing it. "
              "CSV and TSV checks establish quoting syntax. " + (
                  "The document pass parses YAML streams and walks the PDF page trees. " if documents else ""
              ) + "Image assets receive byte hashes here. "
              "The [publication checks](docs/research/EDITION_CHECKS.md) and [Lean builds](FORMALIZATION.md) exercise those artifacts separately. "
              "A file passing these checks still needs mathematical review of its claims.", "",
              "## Coverage by folder", "", "| Folder | Paths | Bytes | Text lines |", "|---|---:|---:|---:|"]
    for folder, group in sorted(folders.items()):
        report.append(f"| {folder} | {len(group)} | {sum(r['bytes'] for r in group):,} | {sum(r['lines'] for r in group):,} |")
    report += ["", "## Coverage by check", "", "| Check | Paths |", "|---|---:|"]
    report += [f"| {method} | {n} |" for method,n in sorted(test_counts.items())]
    report += ["", "## Diagnostics", ""]
    report += [f"- {r['path']} — {r['diagnostic']}" for r in bad] or ["Every selected file passed its recorded check."]
    if "docs/research/FIELD_AUDIT.md" in paths:
        report += ["", "The [field-level audit](docs/research/FIELD_AUDIT.md) identifies the failed-run logs and the transcription accompanying the preserved manuscript extraction."]
    report += ["", "## Duplicate bytes", "",
               f"{len(duplicates)} groups of byte-identical files exceed 1 KiB. The grouped paths below are the ten largest by repeated bytes. Published and historical copies can have distinct provenance.", ""]
    report += ["- " + " · ".join(r["path"] for r in group) for group in duplicates[:10]]
    write("AUDIT_REVIEW.md", report)
    notes = [
        ("AU01","issue",f"{generated} tracked files match lab/out or the log suffix rules.","Inventory generated flag","Replay the relevant generator.","open"),
        ("AU02","gap",f"{untracked} visible untracked files in this selection. A commit contains tracked files only.","Git path selection","Use working-tree mode to inventory pending files.","accepted"),
        ("AU03","issue",f"{len(duplicates)} duplicate-content groups over 1 KiB.","SHA-256 groups","Preserve independent evidence and release copies.","accepted"),
        ("AU04","concern","Byte-identical copies can have different evidentiary roles.","AUDIT_REVIEW.md duplicate groups","Review provenance before consolidating.","open"),
        ("AU05","error",f"{invalid} register rows violate the class, status or evidence-label vocabulary.","FINDINGS.tsv and BOUND_ZOO.csv","Replay the registry-schema test.","open" if invalid else "fixed"),
        ("AU06","blindspot",f"{len(docs)} Markdown and text documents indexed. The census measures source coverage; semantic review is claim-specific.","AUDIT_DOC_MAP.md","Review each research claim against its identified evidence.","open"),
        ("AU07","issue",f"The largest file is {max(rows,key=lambda r:r['bytes'])['path']}.","Inventory byte counts","Use the document map to navigate the source.","accepted"),
        ("AU08","hole",f"{totals['sorry']} text lines mention sorry across {sum(r['sorry']>0 for r in rows)} files, including quotations and reports.","Inventory sorry column","Use the Lean axiom audit to identify proof dependencies.","accepted"),
        ("AU09","gap",f"{totals['todo']} standalone TODO, FIXME or XXX markers across {sum(r['todo']>0 for r in rows)} text files.","Inventory todo column","Classify open items at their sources.","open"),
        ("AU10","dilemma",f"The saved claim graph reports {stat} schema violations.","lab/out/dedupe.json counts.schema_violations","Regenerate the graph and compare its receipt.","open" if stat else "fixed"),
        ("AU11","concern",f"{pack} of 10 academic edition formats present.","white-paper/","Run the independent edition verifier to check contents.","fixed" if pack==10 else "open"),
        ("AU12","issue","Navigational counts and edition claims can drift across revisions.","Git revision and report source field","Check each edition against its declared sources.","open"),
        ("AU13","error",f"{len(bad)} parser or missing-file diagnostics, including {len(missing)} missing paths. {len(replaced)} files contain the literal Unicode replacement character, including tests that quote it.","Inventory diagnostic and replacement_chars columns","Inspect the individual paths in their original context.","open" if bad else "accepted"),
    ]
    with (out / "AUDIT_FINDINGS.tsv").open("w", encoding="utf-8", newline="") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("id","class","finding","evidence","next","status","label"))
        w.writerows([*row,"computer-assisted"] for row in notes)
    print(json.dumps(dict(source=source, files=len(rows), checks=dict(test_counts), diagnostics=len(bad), **totals), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", help="Inventory immutable Git blobs at the named revision. Default: Git-visible working files.")
    parser.add_argument("--documents", action="store_true",
                        help="Also parse YAML and PDF page trees using the publication dependency lock.")
    parser.add_argument("--out-dir", type=Path, default=ROOT, help="Directory for the four audit reports.")
    args = parser.parse_args()
    render(ROOT, args.ref, args.out_dir, args.documents)
