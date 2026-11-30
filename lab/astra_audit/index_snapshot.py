"""Index captured bytes, archive members, PDF pages, code points and model tokens locally.

Dependencies: tiktoken (o200k_base), PyMuPDF, Pillow. Source files are never executed.
The SQLite database contains local content. Choose an output outside published trees.
"""
from __future__ import annotations

import argparse
from array import array
import ast
from collections import Counter
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import sqlite3
import sys
import tarfile
import xml.etree.ElementTree as ET
import zipfile
import zlib

import pymupdf
from PIL import Image
import tiktoken


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


SCHEMA = """
CREATE TABLE entry(scope TEXT, path TEXT, layer TEXT, bytes INTEGER, sha256 TEXT,
                   kind TEXT, text_id TEXT, detail TEXT, PRIMARY KEY(scope,path,layer));
CREATE TABLE body(id TEXT PRIMARY KEY, chars INTEGER, lines INTEGER, tokens INTEGER,
                  distinct_chars INTEGER, alphabet TEXT, token_ids_le BLOB, utf8_z BLOB);
CREATE TABLE line(id TEXT, n INTEGER, char_start INTEGER, char_length INTEGER, role TEXT,
                  flags TEXT, PRIMARY KEY(id,n)) WITHOUT ROWID;
CREATE TABLE issue(scope TEXT, path TEXT, kind TEXT, message TEXT);
"""
FENCE = re.compile(r"^\s*(?:\x60{3}|~{3})")
SIG = re.compile(r"^\s*(?:async def|def|class|theorem|lemma|structure|inductive|fn|pub fn)\s+(\w+)")
ALERT = re.compile(r"\b(sorry|admit|axiom|TODO|FIXME|timed?\s*out|unknown|unverified|refuted|conjecture)\b", re.I)
PACKAGE = {".zip", ".xlsx", ".docx", ".pptx"}
BINARY = {".pyc", ".exe", ".pdb", ".olean", ".u8", ".u16le", ".pack", ".idx", ".rev"}
ROLE = {"": "empty", "#": "heading", "|": "table", ">": "quote"}


def decode(raw, text_extension=False):
    if raw.startswith((b"\xef\xbb\xbf",)):
        return "utf-8", raw.decode("utf8")
    if raw.startswith((b"\xff\xfe", b"\xfe\xff")):
        enc = "utf-16-le" if raw.startswith(b"\xff\xfe") else "utf-16-be"
        return enc, raw.decode(enc)
    if b"\0" in raw and not text_extension:
        return None, None
    try:
        return "utf-8", raw.decode("utf8")
    except UnicodeDecodeError:
        return None, None


class Index:
    def __init__(self, conn):
        self.db = conn
        self.enc = tiktoken.get_encoding("o200k_base")
        self.known = set()

    def add_text(self, text):
        raw = text.encode()
        key = digest(raw)
        if key in self.known:
            return key
        self.known.add(key)
        ids = self.enc.encode_ordinary(text)
        if self.enc.decode_bytes(ids) != raw:
            raise ValueError("token round trip")
        numbers = array("I", ids)
        if numbers.itemsize != 4:
            raise ValueError("expected uint32")
        if sys.byteorder != "little":
            numbers.byteswap()
        counts = Counter(map(ord, text))
        lines = text.splitlines(keepends=True)
        if "".join(lines) != text:
            raise ValueError("line round trip")
        self.db.execute("INSERT INTO body VALUES (?,?,?,?,?,?,?,?)",
                        (key, len(text), len(lines), len(ids), len(counts),
                         json.dumps(sorted(counts.items())), zlib.compress(numbers.tobytes()),
                         zlib.compress(raw)))
        offset = 0
        rows = []
        for n, line in enumerate(lines, 1):
            clean = line.lstrip()
            role = "math/code" if SIG.match(line) else ROLE.get(clean[:1], "text/data")
            if FENCE.match(line):
                role = "fence"
            flags = {s.lower() for s in ALERT.findall(line)}
            if "\ufffd" in line:
                flags.add("replacement-char")
            if "\0" in line:
                flags.add("nul-character")
            if any(c in line for c in "\u202a\u202b\u202d\u202e\u2066\u2067\u2068\u2069"):
                flags.add("bidi-control")
            rows.append((key, n, offset, len(line), role, ",".join(sorted(flags))))
            offset += len(line)
        assert offset == len(text)
        self.db.executemany("INSERT INTO line VALUES (?,?,?,?,?,?)", rows)
        return key

    def issue(self, scope, path, kind, message):
        self.db.execute("INSERT INTO issue VALUES (?,?,?,?)", (scope, path, kind, str(message)))

    def entry(self, scope, path, layer, raw, kind, text=None, detail=""):
        self.db.execute("INSERT INTO entry VALUES (?,?,?,?,?,?,?,?)",
                        (scope, path, layer, len(raw), digest(raw), kind,
                         None if text is None else self.add_text(text), detail))

    def inspect(self, scope, path, raw, layer):
        suffix = PurePosixPath(path).suffix.lower()
        child = lambda name, data: self.inspect(scope, path + "!/" + name, data, "embedded")
        if path.startswith(".git/objects/") or path in {".git/index", ".git/objects/info/commit-graph"}:
            return self.entry(scope, path, layer, raw, "git-storage")
        try:
            if suffix in PACKAGE and zipfile.is_zipfile(io.BytesIO(raw)):
                with zipfile.ZipFile(io.BytesIO(raw)) as z:
                    self.entry(scope, path, layer, raw, "zip-container", detail=str(len(z.infolist())))
                    for member in z.infolist():
                        if not member.is_dir():
                            child(member.filename, z.read(member))
                return
            if suffix == ".gz":
                self.entry(scope, path, layer, raw, "gzip")
                child(PurePosixPath(path).stem, gzip.decompress(raw))
                return
            if suffix == ".tar":
                self.entry(scope, path, layer, raw, "tar")
                with tarfile.open(fileobj=io.BytesIO(raw)) as t:
                    for info in t:
                        if info.isfile():
                            child(info.name, t.extractfile(info).read())
                return
            if raw.startswith(b"%PDF"):
                with pymupdf.open(stream=raw, filetype="pdf") as doc:
                    self.entry(scope, path, layer, raw, "pdf", detail=str(len(doc)))
                    for i, page in enumerate(doc, 1):
                        txt = page.get_text()
                        pg = path + f"!/page-{i:04d}"
                        self.entry(scope, pg, "page", txt.encode(), "pdf-page", txt,
                                   detail=f"{len(page.get_images())} image references")
                        if not txt.strip():
                            self.issue(scope, pg, "empty-text-layer", "page has no extracted text")
                return
            if suffix in {".png", ".jpg", ".jpeg", ".gif", ".webp"}:
                with Image.open(io.BytesIO(raw)) as img:
                    img.load()
                    meta = f"{img.format} {img.size} {img.mode}, pixel-sha256 {digest(img.tobytes())}"
                return self.entry(scope, path, layer, raw, "image", detail=meta)
            if suffix in BINARY:
                return self.entry(scope, path, layer, raw, "binary")
            enc, txt = decode(raw, suffix in {".txt", ".md", ".csv", ".tsv"})
            if enc is None:
                self.issue(scope, path, "opaque", "no strict UTF text decoding")
                return self.entry(scope, path, layer, raw, "opaque")
            assert txt.encode(enc) == raw
            self.entry(scope, path, layer, raw, "text", txt, enc)
            content = txt.lstrip("\ufeff")
            if suffix == ".py":
                ast.parse(content)
            elif suffix in {".json", ".ilean"}:
                json.loads(content)
            elif suffix == ".jsonl":
                for n, row in enumerate(content.splitlines(), 1):
                    if row.strip():
                        try:
                            json.loads(row)
                        except ValueError as exc:
                            self.issue(scope, path, "jsonl", f"line {n}: {exc}")
            elif suffix in {".xml", ".xsd", ".svg", ".rels"}:
                ET.fromstring(content)
            elif suffix in {".csv", ".tsv"}:
                separator = "," if suffix == ".csv" else "\t"
                reader = csv.reader(io.StringIO(content, newline=""), delimiter=separator, strict=True)
                widths = Counter(map(len, reader))
                if len(widths) > 1:
                    self.issue(scope, path, "ragged-table", sorted(widths.items()))
        except (ValueError, SyntaxError, RuntimeError, OSError, csv.Error, ET.ParseError,
                zipfile.BadZipFile, tarfile.TarError) as exc:
            self.issue(scope, path, "parser", exc)
            if not self.db.execute("SELECT 1 FROM entry WHERE scope=? AND path=? AND layer=?",
                                   (scope, path, layer)).fetchone():
                self.entry(scope, path, layer, raw, "parse-error")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot_dir", type=Path)
    parser.add_argument("--database", default="audit.sqlite")
    args = parser.parse_args()
    folder = args.snapshot_dir
    snapshot = json.loads((folder / "snapshot.json").read_text("utf8"))
    target = folder / args.database
    if target.exists():
        raise FileExistsError(target)
    with sqlite3.connect(target) as conn:
        conn.executescript(SCHEMA)
        analyzer = Index(conn)
        for scope, path, size, key in snapshot["files"]:
            raw = (folder / "objects" / key).read_bytes()
            assert len(raw) == size and digest(raw) == key
            analyzer.inspect(scope, path, raw, "file")
        total = conn.execute("SELECT COUNT(*) FROM entry WHERE layer='file'").fetchone()[0]
        assert total == len(snapshot["files"])
        conn.execute("CREATE INDEX by_content ON entry(text_id)")
        print("physical and Git tree entries", total)
        print("all records", conn.execute("SELECT COUNT(*) FROM entry").fetchone()[0])
        print("integrity", conn.execute("PRAGMA integrity_check").fetchone()[0])


if __name__ == "__main__":
    main()
