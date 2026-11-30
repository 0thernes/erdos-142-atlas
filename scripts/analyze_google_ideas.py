#!/usr/bin/env python3
"""Segment and index the Google AI Search Ideas dump.

The file is a series of AI answers (blank-line separated), with numbered sections
and 40+ inline URLs. This script builds a readable map so the dump can be audited
claim by claim rather than trusted as prose.
"""
from __future__ import annotations

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "Google AI Search Ideas.txt"
OUT = ROOT / "google-ai-search"
OUT.mkdir(exist_ok=True)

text = SRC.read_text(encoding="utf-8", errors="replace")
lines = text.splitlines()

# Blocks: split on 2+ blank lines; keep line ranges.
blocks = []
start = 0
for i, line in enumerate(lines + [""]):
    if i == len(lines) or (line.strip() == "" and i + 1 < len(lines) and lines[i + 1].strip() == ""):
        chunk = [l for l in lines[start:i] if l.strip()]
        if chunk:
            blocks.append((start + 1, i, chunk))
        start = i + 2 if i + 2 <= len(lines) else len(lines)

# merge tiny fragments into the previous block
merged = []
for s, e, chunk in blocks:
    if merged and (e - s) < 3:
        ps, pe, pchunk = merged[-1]
        merged[-1] = (ps, max(pe, e), pchunk + [""] + chunk)
    else:
        merged.append((s, e, chunk))

url_re = re.compile(r"https?://[^\s\)\],]+")
idx = ["# Google AI Search Ideas — segment map", "",
       f"Source: `Google AI Search Ideas.txt` ({len(text):,} chars, {len(lines):,} lines, {len(merged)} blocks, "
       f"{len(url_re.findall(text))} URL mentions).", "",
       "Each block is an AI answer or answer fragment. The map gives the first line and the section-like lines; the",
       "fidelity audit (`FIDELITY.md`) checks the claims against the current 2026-11-30 frontier.", ""]
urls = []
for n, (s, e, chunk) in enumerate(merged, start=1):
    head = chunk[0][:240]
    titles = [l.strip() for l in chunk if 0 < len(l.strip()) <= 90 and not l.strip().endswith((".", ":", ";", ",", "?", "!"))]
    nums = [l.strip() for l in chunk if re.match(r"^\s*\d+[\.\)]\s", l)]
    idx.append(f"## Block {n:02d} (lines {s}–{e}, {len(chunk)} nonblank)")
    idx.append(f"- First: {head}")
    if titles:
        idx.append(f"- Headings: " + " | ".join(titles[:6]))
    if nums:
        idx.append(f"- Numbered: " + " | ".join(nums[:8]))
    found = url_re.findall("\n".join(chunk))
    if found:
        idx.append(f"- URLs: " + ", ".join(sorted(set(found))[:6]))
    idx.append("")
    for u in sorted(set(found)):
        urls.append((u, n, s))

(OUT / "INDEX.md").write_text("\n".join(idx) + "\n", encoding="utf-8")
with (OUT / "URLS.tsv").open("w", encoding="utf-8") as f:
    f.write("url\tblock\tline\n")
    for u, n, s in urls:
        f.write(f"{u}\t{n}\t{s}\n")

# idea-marker extract
markers = ("idea", "approach", "method", "route", "strategy", "tactic", "conjecture", "what if", "could",
           "promising", "unorthodox", "angle", "lens", "attack", "program", "experiment", "compute", "SAT",
           "Lean", "AI ", "benchmark", "prize", "loophole")
hits = []
for i, line in enumerate(lines, start=1):
    low = line.lower()
    if any(m.lower() in low for m in markers) and len(line.strip()) > 40:
        hits.append((i, line.strip()[:300]))
with (OUT / "MARKERS.tsv").open("w", encoding="utf-8") as f:
    f.write("line\ttext\n")
    for i, line in hits:
        f.write(f"{i}\t{line}\n")

print(f"blocks={len(merged)} urls={len(urls)} markers={len(hits)} chars={len(text)}")
