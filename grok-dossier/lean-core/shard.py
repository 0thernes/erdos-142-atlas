#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Split GrokFinite.lean into a definitions module and N theorem shards for parallel kernel checking.

Writes <out>/GrokFinite.lean (definitions only; imported by the shards and by TamperMustFail.lean)
and <out>/GrokFiniteShard{i}.lean. Every theorem of the source lands in exactly one shard, verbatim,
with its doc comment; the script prints the theorem count so run.sh can compare it with the source."""
import re, sys
from pathlib import Path

src, out, n = Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3])
lines = src.read_text(encoding="utf-8").split("\n")
first = next(i for i, l in enumerate(lines) if l.startswith("theorem"))
while first > 0 and (lines[first - 1].startswith(("/--", "/-!")) or lines[first - 1].strip() == ""):
    first -= 1
header = lines[:first]
end = max(i for i, l in enumerate(lines) if l.startswith("end GrokFinite"))
items, doc, cur, indoc = [], [], None, False
for l in lines[first:end]:
    if indoc:
        doc.append(l); indoc = "-/" not in l; continue
    if l.startswith("/--"):
        doc = [l]; indoc = "-/" not in l; cur = None; continue
    if l.startswith("/-!") or l.strip() == "":
        cur = None; continue
    if l.startswith("theorem"):
        cur = doc + [l]; items.append(cur); doc = []; continue
    if cur is None:
        sys.exit(f"shard.py: unexpected line outside a theorem: {l!r}")
    cur.append(l)
out.mkdir(parents=True, exist_ok=True)
(out / "GrokFinite.lean").write_text("\n".join(header + ["end GrokFinite", ""]), encoding="utf-8")
for s in range(n):
    body = [l for k, it in enumerate(items) if k % n == s for l in it]
    (out / f"GrokFiniteShard{s}.lean").write_text(
        "\n".join(["import GrokFinite", "namespace GrokFinite", ""] + body + ["", "end GrokFinite", ""]), encoding="utf-8")
print(len(items))
