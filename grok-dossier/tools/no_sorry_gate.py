#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""CI gate: no `sorry`, `admit`, `native_decide` or new `axiom` in Grok-owned Lean files.

Scans tracked grok-dossier/**/*.lean after removing comments and string literals. Other seats'
drafts are not scanned (they are fenced by scripts/lean_sorry_fence_audit.py). Exit 1 on a hit."""
import re, subprocess, sys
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

files = subprocess.run(["git", "ls-files", "grok-dossier/*.lean"], cwd=ROOT, capture_output=True, text=True).stdout.split()
files = [f for f in files if not f.endswith("TamperMustFail.lean")]
hits = []
for f in files:
    src = code((ROOT / f).read_text(encoding="utf-8"))
    for m in BAD.finditer(src):
        hits.append(f"{f}:{src.count(chr(10), 0, m.start()) + 1}: {m.group(0).strip()}")
print("\n".join(hits) if hits else f"NO_SORRY_OK: {len(files)} Grok Lean files, no sorry/admit/native_decide/axiom")
sys.exit(1 if hits else 0)
