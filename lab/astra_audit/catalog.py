"""Write a per-entry reading index and a physical local/main comparison for a snapshot."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
import posixpath
import re
import sqlite3
from urllib.parse import unquote, urlsplit
import zlib


def describe(path, kind, text, detail):
    if kind != "text":
        if kind == "pdf-page":
            return " ".join(text.split()[:18])
        return detail
    lines = [s.strip() for s in text.splitlines() if s.strip()]
    if not lines:
        return "empty file"
    if path.endswith((".md", ".mdc")):
        heads = [s.lstrip("# ") for s in lines if re.match(r"^#{1,3} ", s)]
        return " / ".join(heads[:7]) or lines[0]
    if path.endswith((".py", ".lean", ".rs", ".c", ".cpp")):
        names = re.findall(r"(?m)^\s*(?:def|class|fn|theorem|lemma|structure|inductive|static void|int)\s+(\w+)", text)
        return "Declarations: " + ", ".join(names[:14]) if names else lines[0]
    if path.endswith((".json", ".ilean")):
        try:
            item = json.loads(text.lstrip("\ufeff"))
            if isinstance(item, dict):
                return "Keys: " + ", ".join(item.keys())[:210]
            if isinstance(item, list):
                return f"{len(item)} array elements"
        except ValueError:
            pass
    if path.endswith((".log", ".err")):
        return lines[-1]
    return lines[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("--database", default="reviewed.sqlite")
    args = parser.parse_args()
    base = args.snapshot
    snapshot = json.loads((base / "snapshot.json").read_text("utf-8"))
    conn = sqlite3.connect(base / args.database)
    paths = {}
    for scope, path, _, key in snapshot["files"]:
        paths.setdefault(scope, {})[path] = key
    objects = base / "objects"
    main_tree = paths["main"]
    states = Counter()
    references = []
    query = """SELECT scope,path,layer,bytes,sha256,kind,detail,chars,lines,tokens,utf8_z
               FROM entry LEFT JOIN body ON body.id=entry.text_id ORDER BY scope,path,layer"""
    with (base / "file-catalog.tsv").open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, delimiter="\t")
        out.writerow(("scope", "path", "layer", "bytes", "sha256", "kind", "comparison",
                      "unicode_codepoints", "lines", "o200k_tokens", "outline_or_evidence"))
        for scope, path, layer, size, key, kind, detail, chars, lines, tokens, packed in conn.execute(query):
            text = zlib.decompress(packed).decode() if packed else ""
            comparison = ""
            if scope == "workspace" and layer == "file":
                if path.startswith(".git/"):
                    comparison = "git-internal"
                elif path not in main_tree:
                    comparison = "working-tree only"
                elif key == main_tree[path]:
                    comparison = "byte-identical"
                else:
                    normalized = lambda h: (objects / h).read_bytes().replace(b"\r\n", b"\n")
                    comparison = ("only CRLF normalization" if normalized(key) == normalized(main_tree[path])
                                  else "content differs")
                states[comparison] += 1
            desc = describe(path, kind, text, detail).replace("\x00", "<NUL>")
            out.writerow((scope, path, layer, size, key, kind, comparison, chars, lines, tokens, desc[:260]))
            if scope in {"main", "workspace"} and layer == "file" and path.endswith(".md"):
                targets = paths[scope]
                for n, line in enumerate(text.splitlines(), 1):
                    for ref in re.finditer(r"\]\((?:<([^>]+)>|([^\s()]+))\)", line):
                        dest = ref[1] or ref[2]
                        try:
                            parsed = urlsplit(dest)
                        except ValueError:
                            continue
                        if parsed.scheme or parsed.netloc or not parsed.path:
                            continue
                        target = posixpath.normpath(posixpath.join(posixpath.dirname(path), unquote(parsed.path)))
                        if target not in targets and not any(s.startswith(target.rstrip("/")+"/") for s in targets):
                            references.append((scope, path, n, dest, target))
    with (base / "relative-link-candidates.tsv").open("w", encoding="utf-8", newline="") as f:
        writer = csv.writer(f, delimiter="\t")
        writer.writerow(("scope", "path", "line", "reference", "resolved path absent in snapshot"))
        writer.writerows(references)
    print("local/main", dict(states))
    print("missing relative-link candidates", dict(Counter(x[0] for x in references)))
    print("file entries", sum(len(y) for y in paths.values()), "archived and page entries",
          conn.execute("SELECT COUNT(*) FROM entry WHERE layer!='file'").fetchone()[0])


if __name__ == "__main__":
    main()
