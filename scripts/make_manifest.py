#!/usr/bin/env python3
"""Write MANIFEST.sha256 and RELEASE_MANIFEST.sha256 from the git index.

Hashes the *committed/indexed* content (LF-normalized per .gitattributes), so the
manifest verifies on a fresh clone. Tracked files only; skips caches and the
manifests themselves.
"""
from __future__ import annotations

import hashlib
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP_FILES = {"MANIFEST.sha256", "RELEASE_MANIFEST.sha256"}


def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], cwd=ROOT, capture_output=True, check=True).stdout


def main() -> None:
    names = git("ls-tree", "-r", "HEAD", "--name-only", "-z").decode("utf-8").split("\0")
    names = sorted(n for n in names if n)
    rows = []
    total = 0
    for name in names:
        if name in SKIP_FILES:
            continue
        data = git("cat-file", "blob", f"HEAD:{name}")
        total += len(data)
        rows.append((name, len(data), hashlib.sha256(data).hexdigest()))

    body = "\n".join(f"{digest}  {rel}" for rel, _, digest in rows) + "\n"
    (ROOT / "MANIFEST.sha256").write_bytes(body.encode("utf-8"))
    header = (
        "# RELEASE_MANIFEST.sha256 — Erdős #142 atlas v0.1.0 (2026-11-29)\n"
        "# Hashes are of the git-indexed (LF) content; verify with: sha256sum -c RELEASE_MANIFEST.sha256\n"
    )
    (ROOT / "RELEASE_MANIFEST.sha256").write_bytes((header + body).encode("utf-8"))
    print(f"{len(rows)} tracked files, {total:,} bytes")
    print("wrote MANIFEST.sha256 and RELEASE_MANIFEST.sha256")


if __name__ == "__main__":
    main()
