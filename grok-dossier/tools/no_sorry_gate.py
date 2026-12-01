#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""CI gate: no `sorry`, `admit`, `native_decide` or new `axiom` in Grok-owned Lean files.

Scans tracked grok-dossier/**/*.lean after removing comments and string literals. Other seats'
drafts are not scanned (they are fenced by scripts/lean_sorry_fence_audit.py). Exit 1 on a hit."""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BAD = re.compile(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s", re.M)

def code(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i): depth += 1; i += 2; continue
        if depth and text.startswith("-/", i): depth -= 1; i += 2; continue
        if depth: out.append("\n" if text[i] == "\n" else " "); i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i); i = len(text) if j < 0 else j; continue
        if text[i] == '"':
            j = i + 1
            while j < len(text) and text[j] != '"': j += 2 if text[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(text[i]); i += 1
    return "".join(out)

def main(root=ROOT):
    try:
        result = subprocess.run(["git", "ls-files", "-z", "--", "grok-dossier/*.lean"],
                                cwd=root, capture_output=True, check=True)
    except (OSError, subprocess.CalledProcessError) as error:
        detail = os.fsdecode(error.stderr).strip() if isinstance(error, subprocess.CalledProcessError) else str(error)
        print(f"Unable to enumerate tracked Grok Lean files: {detail}", file=sys.stderr)
        return 2

    fixture = "grok-dossier/lean-core/TamperMustFail.lean"
    files = [os.fsdecode(item) for item in result.stdout.split(b"\0") if item]
    files = [name for name in files if name != fixture]
    if not files:
        print("No tracked Grok Lean source files to scan.", file=sys.stderr)
        return 2

    hits = []
    for name in files:
        try:
            src = code((root / name).read_text(encoding="utf-8"))
        except (OSError, UnicodeError) as error:
            print(f"Unable to read {name}: {error}", file=sys.stderr)
            return 2
        for match in BAD.finditer(src):
            line = src.count("\n", 0, match.start()) + 1
            hits.append(f"{name}:{line}: {match.group(0).strip()}")
    if hits:
        print("\n".join(hits))
        return 1
    print(f"NO_SORRY_OK: {len(files)} Grok Lean files, no sorry/admit/native_decide/axiom")
    return 0


if __name__ == "__main__":
    sys.exit(main())
