"""Read lines, tokens or the Unicode histogram for one exact snapshot entry."""
import argparse
from array import array
import json
from pathlib import Path
import sqlite3
import sys
import zlib


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("database", type=Path)
    ap.add_argument("scope", choices=["workspace", "main", "white", "checklist"])
    ap.add_argument("path")
    ap.add_argument("--lines", nargs=2, type=int, metavar=("FIRST", "LAST"))
    ap.add_argument("--tokens", nargs=2, type=int, metavar=("FIRST", "LAST"))
    ap.add_argument("--alphabet", action="store_true")
    a = ap.parse_args()
    with sqlite3.connect(a.database.resolve().as_uri() + "?mode=ro", uri=True) as db:
        row = db.execute("""SELECT kind,bytes,sha256,detail,utf8_z,token_ids_le,alphabet
                            FROM entry LEFT JOIN body ON text_id=id WHERE scope=? AND path=?""",
                         (a.scope, a.path)).fetchone()
    if row is None:
        ap.error("No such entry; see file-catalog.tsv")
    kind, size, sha, detail, txt, tok, alpha = row
    print(kind, size, sha, detail)
    if txt is None:
        return
    if a.lines or not (a.tokens or a.alphabet):
        first, last = a.lines or (1, 20)
        if first < 1 or last < first:
            ap.error("Line bounds are one-based and inclusive")
        lines = zlib.decompress(txt).decode().splitlines()
        for i in range(first, min(len(lines), last)+1):
            print(f"{i}\t{lines[i-1]}")
    if a.tokens:
        first, last = a.tokens
        if first < 1 or last < first:
            ap.error("Token bounds are one-based and inclusive")
        ids = array("I")
        ids.frombytes(zlib.decompress(tok))
        if sys.byteorder != "little":
            ids.byteswap()
        print(list(ids[first-1:last]))
    if a.alphabet:
        for code, count in json.loads(alpha):
            print(f"U+{code:04X}\t{count}")


if __name__ == "__main__":
    main()
