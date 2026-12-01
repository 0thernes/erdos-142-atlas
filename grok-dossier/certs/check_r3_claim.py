#!/usr/bin/env python3
"""Require GrokCor54.r3Claim to match the committed OEIS A003002 table.

The Lean list is a *claimed* table; this check only prevents drift from
opus-dossier/data/b003002.txt. It does not prove agreement with maxCard.
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "grok-dossier/lean-ci/proofs/GrokCor54.lean"
OEIS = ROOT / "opus-dossier/data/b003002.txt"


def oeis_values(path: Path) -> list[int]:
    exact: dict[int, int] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0].lstrip("-").isdigit():
            exact[int(fields[0])] = int(fields[1])
    if not exact or min(exact) != 0:
        raise SystemExit(f"{path}: expected a table starting at n = 0")
    return [exact[i] for i in range(max(exact) + 1)]


def lean_values(path: Path) -> list[int]:
    text = path.read_text(encoding="utf-8")
    match = re.search(
        r"def r3Claim : List ℕ :=\s*\[(.*?)\]",
        text,
        re.S,
    )
    if not match:
        raise SystemExit(f"{path}: could not find def r3Claim")
    nums = [int(x) for x in re.findall(r"-?\d+", match.group(1))]
    if len(nums) < 2:
        raise SystemExit(f"{path}: r3Claim is too short ({len(nums)})")
    return nums


def main() -> int:
    oeis = oeis_values(OEIS)
    lean = lean_values(LEAN)
    n = min(len(oeis), len(lean), 212)
    if len(lean) < 212:
        print(f"r3Claim has {len(lean)} entries, expected at least 212", file=sys.stderr)
        return 1
    bad = [(i, lean[i], oeis[i]) for i in range(n) if lean[i] != oeis[i]]
    if bad:
        print(f"r3Claim disagrees with {OEIS.relative_to(ROOT)} at {len(bad)} indices:", file=sys.stderr)
        for i, got, want in bad[:12]:
            print(f"  n={i}: lean={got} oeis={want}", file=sys.stderr)
        return 1
    print(f"R3_CLAIM_OK compared {n} entries (lean {len(lean)}, oeis {len(oeis)})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
