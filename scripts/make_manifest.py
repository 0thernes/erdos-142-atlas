#!/usr/bin/env python3
"""Write or verify both atlas manifests from one Git tree."""
from __future__ import annotations

import argparse
import hashlib
import io
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP_FILES = {"MANIFEST.sha256", "RELEASE_MANIFEST.sha256"}


def git(*args: str, data: bytes | None = None) -> bytes:
    return subprocess.run(["git", *args], input=data, cwd=ROOT, capture_output=True, check=True).stdout


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true",
                        help="Use the staged index instead of HEAD.")
    parser.add_argument("--check", action="store_true",
                        help="Verify the manifests stored in the selected tree without rewriting files.")
    args = parser.parse_args()
    tree = git("write-tree").decode().strip() if args.staged else "HEAD"
    entries = {}
    manifest_blobs = {}
    for item in git("ls-tree", "-rz", tree).split(b"\0"):
        if item:
            info, path = item.split(b"\t", 1)
            _, kind, oid = info.split()
            name = path.decode("utf-8")
            if kind != b"blob":
                raise ValueError(f"Cannot hash {name} as a Git blob")
            if name in SKIP_FILES:
                manifest_blobs[name] = oid
            else:
                entries[name] = oid

    # Object IDs pin the source even if a contributor advances HEAD mid-build.
    ids = sorted(set(entries.values()))
    stream = io.BytesIO(git("cat-file", "--batch", data=b"".join(oid + b"\n" for oid in ids)))
    hashes = {}
    sizes = {}
    for oid in ids:
        actual, kind, length = stream.readline().split()
        size = int(length)
        blob = stream.read(size)
        if actual != oid or kind != b"blob" or len(blob) != size or stream.read(1) != b"\n":
            raise ValueError(f"Malformed Git batch record for {oid!r}")
        hashes[oid] = hashlib.sha256(blob).hexdigest()
        sizes[oid] = size

    body = "".join(f"{hashes[entries[name]]}  {name}\n" for name in sorted(entries))
    header = (
        f"# RELEASE_MANIFEST.sha256 — Erdős #142 atlas v{git('cat-file', 'blob', entries['VERSION']).decode().strip()}\n"
        "# Hashes use committed Git blob bytes. Verify an LF checkout with sha256sum -c RELEASE_MANIFEST.sha256\n"
    )
    total = sum(sizes[oid] for oid in entries.values())
    print(f"{len(entries)} tracked files, {total:,} bytes")
    expected = {"MANIFEST.sha256": body, "RELEASE_MANIFEST.sha256": header + body}
    if args.check:
        stale = [name for name, contents in expected.items()
                 if name not in manifest_blobs or git("cat-file", "blob", manifest_blobs[name]) != contents.encode("utf-8")]
        if stale:
            raise SystemExit("Missing or stale in the selected Git tree: " + ", ".join(stale))
        print("verified MANIFEST.sha256 and RELEASE_MANIFEST.sha256")
    else:
        for name, contents in expected.items():
            (ROOT / name).write_bytes(contents.encode("utf-8"))
        print("wrote MANIFEST.sha256 and RELEASE_MANIFEST.sha256")


if __name__ == "__main__":
    main()
