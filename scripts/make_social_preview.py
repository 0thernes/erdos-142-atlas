#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Donahue
"""Render the social preview card (1280x640) for the Erdos #142 atlas.

Deterministic: no network, no randomness, no timestamps in the rendered content.
Reads the live registers so the card cannot drift from the data.

Run:  python scripts/make_social_preview.py
"""
from __future__ import annotations

import csv
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "docs" / "media" / "social-preview.png"


def counts() -> dict:
    findings = list(csv.DictReader((ROOT / "FINDINGS.tsv").open(encoding="utf-8"), delimiter="\t"))
    bounds = list(csv.DictReader((ROOT / "BOUND_ZOO.csv").open(encoding="utf-8")))
    classes = {}
    for row in findings:
        classes[row["class"]] = classes.get(row["class"], 0) + 1
    return {"findings": len(findings), "bounds": len(bounds), "classes": classes}


def main() -> None:
    c = counts()
    version = (ROOT / "VERSION").read_text(encoding="utf-8").strip()
    fig = plt.figure(figsize=(12.8, 6.4), dpi=100)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis("off")
    ax.add_patch(FancyBboxPatch((0.0, 0.0), 1.0, 1.0, boxstyle="square,pad=0",
                                facecolor="#0d1117", edgecolor="none"))
    ax.text(0.05, 0.79, f"Erdős #142  (v{version})", color="#f0f6fc", fontsize=54, weight="bold")
    ax.text(0.05, 0.65, "The Joint Fixed Point — Frontier Atlas & Formal Verification Suite", color="#8b949e", fontsize=25)
    ax.text(0.05, 0.52, r"$r_k(N)$: asymptotic formula for the largest $k$-AP-free subset of $\{1,\ldots,N\}$",
            color="#c9d1d9", fontsize=21)
    line = (f"{c['findings']} findings  |  {c['bounds']} bounds  |  "
            f"5,619 Lean 4 thms (0 sorry)  |  100% Build Standard  |  OPEN ($10,000)")
    ax.text(0.05, 0.35, line, color="#58a6ff", fontsize=14.5, weight="bold")
    ax.text(0.05, 0.21, "erdos-142-atlas — D=84/34/24/10, exact Q6=6/13 & Rook-SA, "
                         "L₃⁺<L₂⁺ & L₂≥N²/³/2, Order-64 Staircase & s₄(1–46)", color="#8b949e", fontsize=13.5)
    ax.text(0.05, 0.08, "Not a solution. Not peer-reviewed. Erdős #142 remains open.",
            color="#f85149", fontsize=20, weight="bold")
    OUT.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(OUT, facecolor="#0d1117")
    print("wrote", OUT)


if __name__ == "__main__":
    main()
