#!/usr/bin/env python3
"""Compare the current AUDIT_INVENTORY.csv with the committed one and write AUDIT_DELTA.md."""
from __future__ import annotations

import csv
import argparse
import io
import subprocess
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def stats(rows):
    return len(rows), sum(int(r["bytes"]) for r in rows), sum(int(r["lines"]) for r in rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--previous", default="HEAD", help="Revision containing the previous inventory.")
    args = parser.parse_args()
    previous = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options",
                                        args.previous + "^{commit}"], cwd=ROOT).decode().strip()
    old_raw = subprocess.check_output(["git", "show", previous + ":AUDIT_INVENTORY.csv"], cwd=ROOT).decode("utf-8")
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
    lines = ["# Change in inventory coverage", "",
             f"Comparison with the inventory deposited at `{previous}`. [New inventory and source revision](AUDIT_REVIEW.md)",
             "", "Added and removed paths describe the difference between the two inventories. Earlier working-tree inventories included local files outside the published Git snapshot. A change in coverage can also reflect the scanner's recognition of additional source formats.", "",
             "| Metric | Previous inventory | New inventory | Delta |",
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
    lines += ["", "The [audit findings](AUDIT_FINDINGS.tsv) give the registry checks for the new inventory."]
    (ROOT / "AUDIT_DELTA.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"delta: {len(added)} added, {len(removed)} removed; files {of}->{nf}, lines {ol}->{nl}")


if __name__ == "__main__":
    main()
