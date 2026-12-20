#!/usr/bin/env python3
"""Write or verify both atlas manifests from one Git tree."""
from __future__ import annotations

import argparse
import hashlib
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP_FILES = {"MANIFEST.sha256", "RELEASE_MANIFEST.sha256"}


def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=True).stdout


def hash_blobs(oids, *, root=ROOT):
    """Read each distinct object once, using bounded memory for its contents."""
    digests, sizes = {}, {}
    # A file for the small request list lets Git fill stdout while we read it.
    with tempfile.TemporaryFile() as requests:
        requests.writelines(oid + b"\n" for oid in oids)
        requests.seek(0)
        with subprocess.Popen(["git", "cat-file", "--batch", "--buffer"], cwd=root,
                              stdin=requests, stdout=subprocess.PIPE) as child:
            with child.stdout as stream:
                for oid in oids:
                    header = stream.readline().split()
                    if len(header) != 3 or header[:2] != [oid, b"blob"] or not header[2].isdigit():
                        raise ValueError(f"Malformed Git batch header for {oid!r}")
                    sizes[oid] = remaining = int(header[2])
                    digest = hashlib.sha256()
                    while remaining:
                        block = stream.read(min(remaining, 1 << 20))
                        if not block:
                            raise ValueError(f"Truncated Git blob {oid!r}")
                        digest.update(block)
                        remaining -= len(block)
                    if stream.read(1) != b"\n":
                        raise ValueError(f"Malformed Git batch trailer for {oid!r}")
                    digests[oid] = digest.hexdigest()
            if child.wait():
                raise subprocess.CalledProcessError(child.returncode, child.args)
    return digests, sizes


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
    ids = set(entries.values())
    if args.check:
        ids.update(manifest_blobs.values())
    hashes, sizes = hash_blobs(sorted(ids))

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
                 if name not in manifest_blobs or
                 hashes[manifest_blobs[name]] != hashlib.sha256(contents.encode("utf-8")).hexdigest()]
        if stale:
            raise SystemExit("Missing or stale in the selected Git tree: " + ", ".join(stale))
        print("verified MANIFEST.sha256 and RELEASE_MANIFEST.sha256")
    else:
        for name, contents in expected.items():
            (ROOT / name).write_bytes(contents.encode("utf-8"))
        print("wrote MANIFEST.sha256 and RELEASE_MANIFEST.sha256")


if __name__ == "__main__":
    main()
