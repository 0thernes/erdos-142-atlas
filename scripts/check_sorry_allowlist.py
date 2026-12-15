#!/usr/bin/env python3
"""Verify zero unauthorized `sorry`, `admit`, or `partial def` across erdos-142-atlas.

Closes Paranoid Audit F-ISS-05 (Attack #60) and F-CON-04 (Attack #25).
Exits 0 iff:
  1. Every non-comment, non-string occurrence of `sorry` or `admit` in any `.lean` file
     belongs to `SORRY_ALLOWLIST.json` and does not exceed its `max_count`.
  2. Zero non-comment, non-string occurrences of `partial def` exist in any `.lean` file.
"""
from __future__ import annotations

import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ALLOWLIST_PATH = ROOT / "SORRY_ALLOWLIST.json"


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def main() -> int:
    data = json.loads(ALLOWLIST_PATH.read_text(encoding="utf-8"))
    allow = data["allowlist"]

    str_re = re.compile(r'"(?:\\.|[^"\\])*"')
    sorry_re = re.compile(r"\b(sorry|admit)\b")
    partial_re = re.compile(r"\bpartial\s+def\b")

    sorry_counts: dict[str, list[int]] = {}
    partial_hits: list[tuple[str, int, str]] = []
    total_lean = 0

    for p in sorted(ROOT.rglob("*.lean")):
        if ".lake" in p.parts:
            continue
        total_lean += 1
        rel = p.relative_to(ROOT).as_posix()
        clean = strip_lean_comments(p.read_text(encoding="utf-8", errors="replace"))
        for lineno, line in enumerate(clean.splitlines(), 1):
            code = str_re.sub("", line)
            if sorry_re.search(code):
                sorry_counts.setdefault(rel, []).append(lineno)
            if partial_re.search(code):
                partial_hits.append((rel, lineno, line.strip()))

    errors: list[str] = []
    for rel, lines in sorted(sorry_counts.items()):
        if rel not in allow:
            errors.append(f"UNAUTHORIZED sorry/admit in {rel} (lines {lines})")
        else:
            cap = int(allow[rel]["max_count"])
            if len(lines) > cap:
                errors.append(
                    f"EXCESS sorry/admit in {rel}: found {len(lines)} > max_count {cap} (lines {lines})"
                )

    for rel in sorted(allow):
        if not (ROOT / rel).exists():
            errors.append(f"STALE allowlist entry (file missing): {rel}")

    for rel, lineno, snippet in partial_hits:
        errors.append(f"FORBIDDEN partial def in {rel}:{lineno}: {snippet}")

    proved_lean = total_lean - len(allow)
    total_allow_sorries = sum(len(v) for v in sorry_counts.values())
    print(f"Scanned {total_lean} .lean files ({proved_lean} proved/non-allowlisted, {len(allow)} allowlisted).")
    print(f"Allowlisted sorry/admit count: {total_allow_sorries}; unauthorized: {len(errors)}; partial def: {len(partial_hits)}.")

    if errors:
        for err in errors:
            print("FAIL:", err, file=sys.stderr)
        return 1

    print("PASS: 0 unauthorized sorry/admit, 0 partial def across entire erdos-142-atlas.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
