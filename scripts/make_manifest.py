#!/usr/bin/env python3
"""Write MANIFEST.sha256 and RELEASE_MANIFEST.sha256.

Skips .git, caches, and the manifests themselves. Paths are POSIX-style and
sorted. The release manifest is the same set with a header for release use.
"""
from __future__ import annotations

import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SKIP_DIRS = {".git", "__pycache__", ".venv", "venv", "node_modules", ".pytest_cache", ".mypy_cache", ".ruff_cache"}
SKIP_FILES = {"MANIFEST.sha256", "RELEASE_MANIFEST.sha256"}


def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    rows = []
    total = 0
    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if rel.name in SKIP_FILES:
            continue
        size = path.stat().st_size
        total += size
        rows.append((rel.as_posix(), size, sha256(path)))

    body = "\n".join(f"{digest}  {rel}" for rel, _, digest in rows) + "\n"
    (ROOT / "MANIFEST.sha256").write_text(body, encoding="utf-8")
    header = (
        "# RELEASE_MANIFEST.sha256 — Erdős #142 atlas v0.1.0 (2026-11-29)\n"
        "# Same file set as MANIFEST.sha256; verify with: sha256sum -c RELEASE_MANIFEST.sha256\n"
    )
    (ROOT / "RELEASE_MANIFEST.sha256").write_text(header + body, encoding="utf-8")
    print(f"{len(rows)} files, {total:,} bytes")
    print("wrote MANIFEST.sha256 and RELEASE_MANIFEST.sha256")


if __name__ == "__main__":
    main()
