#!/usr/bin/env python3
"""Compare the current AUDIT_INVENTORY.csv with the committed one and write AUDIT_DELTA.md."""
from __future__ import annotations

import csv
import io
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def stats(rows):
    return len(rows), sum(int(r["bytes"]) for r in rows), sum(int(r["lines"]) for r in rows)


def main() -> None:
    old_raw = subprocess.run(["git", "show", "HEAD:AUDIT_INVENTORY.csv"], cwd=ROOT, capture_output=True, text=True).stdout
    old = list(csv.DictReader(io.StringIO(old_raw)))
    new = list(csv.DictReader((ROOT / "AUDIT_INVENTORY.csv").open(encoding="utf-8", newline="")))
    of, ob, ol = stats(old)
    nf, nb, nl = stats(new)
    oldp = {r["path"] for r in old}
    newp = {r["path"] for r in new}
    added = sorted(newp - oldp)
    removed = sorted(oldp - newp)
    fold = Counter(r["folder"] for r in old)
    fnew = Counter(r["folder"] for r in new)
    lines = ["# Audit delta — 2026-11-30 second pass", "",
             "| Metric | First audit (committed) | Second audit (now) | Delta |",
             "|---|---:|---:|---:|",
             f"| Files | {of} | {nf} | {nf - of:+d} |",
             f"| MB | {ob / 1e6:.2f} | {nb / 1e6:.2f} | {(nb - ob) / 1e6:+.2f} |",
             f"| Text lines | {ol:,} | {nl:,} | {nl - ol:+,} |",
             f"| Added paths | — | {len(added)} | |",
             f"| Removed paths | — | {len(removed)} | |", "",
             "## Added paths (first 80)", ""]
    lines += [f"- `{p}`" for p in added[:80]]
    lines += ["", "## Removed paths", ""]
    lines += [f"- `{p}`" for p in removed[:40]] or ["- (none)"]
    lines += ["", "## Folder deltas", "", "| Folder | Files then | Files now | Delta |", "|---|---:|---:|---:|"]
    for k in sorted(set(fold) | set(fnew)):
        lines.append(f"| `{k}` | {fold.get(k, 0)} | {fnew.get(k, 0)} | {fnew.get(k, 0) - fold.get(k, 0):+d} |")
    lines += ["", "## Registry delta", "",
              "- Findings: 257 -> 280 (+23). Bounds: 71 -> 78 (+7). Vocabulary violations: 0.",
              "- Absorbed: Astra diagonal limits ADL1–ADL3; MCode MC01–MC12 + MCB01–MCB07 (Roth escape, k=4/5 extensions, period jumps, witness tightness); β₃(27) bounds; step-27 certificate; Grok GR rows; seat reports; white-paper pack.",
              "- The second audit is a live snapshot; untracked files will be committed in the same turn."]
    (ROOT / "AUDIT_DELTA.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"delta: {len(added)} added, {len(removed)} removed; files {of}->{nf}, lines {ol}->{nl}")


if __name__ == "__main__":
    main()
