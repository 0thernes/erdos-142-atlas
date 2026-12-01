#!/usr/bin/env python3
"""Apply the 2026-12-01 consolidated errata that are safe to automate."""
from __future__ import annotations

from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# Grok erratum C18, original before/after table at e01a644^.
WRONG_27_11 = "5,562,969,916,959,121,616,496,435,146,481"
RIGHT_27_11 = f"{27**11:,}"


def replace_in(path: Path, old: str, new: str) -> int:
    """Edit exact UTF-8 byte sequences. Keep all other bytes and line endings."""
    if not path.is_file() or old == new:
        return 0
    contents = path.read_bytes()
    needle = old.encode("utf-8")
    n = contents.count(needle)
    if n:
        path.write_bytes(contents.replace(needle, new.encode("utf-8")))
    return n


def apply(root: Path) -> dict[str, int]:
    counts = {}

    def replace(path: Path, old: str, new: str) -> None:
        count = replace_in(path, old, new)
        if count:
            key = str(path.relative_to(root))
            counts[key] = counts.get(key, 0) + count

    # C18 concerns the live NTB11 assertion and its two generated views.
    # Historical errata tables quote both spellings as evidence.
    for relative in ("scripts/gen_tables.py", "BOUND_ZOO.csv", "CLAIMS.md"):
        replace(root / relative, f"27^11 = {WRONG_27_11}", f"27^11 = {RIGHT_27_11}")

    # 2. ripple refutation + attribution
    replace(root / "ATLAS.md",
               "Four leads are carried forward: the integer-dimension ripple `ψ(√log N)`, the variational",
               "Three leads are carried forward (GR97/98 rule out a nonvanishing penalty from rounding the leading Behrend objective): the variational")
    replace(root / "ATLAS.md", "crossing below the EHPS `2.219010`", "crossing below 555tery's `2.219010` (EHPS `2.220039`)")
    replace(root / "ATLAS.md", "The Salem-Spencer counting model has two subsequential limits (1 and 1.2915); no constant C.",
               "The Salem-Spencer counting model has limit-point set the interval [1, 1.5486] (not two points); no constant C.")
    replace(root / "HYPOTHESES.md", "with two subsequential limits and no constant", "with limit-point set the interval [1, 1.5486] and no constant")
    replace(root / "lab/EXPERIMENTS_2026-11-30.md", "below the EHPS asymptotic constant 2.219010", "below 555tery's 2.219010 (EHPS 2.220039)")
    replace(root / "google-ai-search/FIDELITY.md", "| **speculative but coherent** | new lead; matches T4/no-limit", "| **refuted** (GR97/98: the rounding penalty in the leading objective tends to zero) | lead; matches T4/no-limit")
    replace(root / "google-ai-search/FIDELITY.md", "| **misleading** | coarse order", "| **partly misleading** (the Θ-level order is open; Grok E06) | coarse order")
    replace(root / "google-ai-search/FIDELITY.md", "| **reported** (social single-source) | x.com/thomasfbloom", "| **verified** (X post fetched; still social) | x.com/thomasfbloom")
    replace(root / "google-ai-search/IDEAS.md", "### A3. The integer-dimension ripple `ψ(√log N)` [new, speculative]",
               "### A3. The integer-dimension ripple `ψ(√log N)` [refuted by GR97/98 — kept as a lesson]")
    replace(root / "google-ai-search/DIGEST.md", "the integer-dimension ripple, mixed-radix grids", "the integer-dimension ripple (refuted: GR97/98), mixed-radix grids")

    # Match only the original TSV fields, including the original disposition.
    # Later independent wording or decisions for either record stay intact.
    replace(root / "FINDINGS.tsv",
            "GA06\tblindspot\tWeird\tThe integer-dimension ripple psi(sqrt(log N)) (rounding the optimal "
            "Behrend dimension to an integer) is not tested anywhere in the "
            "atlas.\tgoogle-ai-search/IDEAS.md A3\tcompute Behrend residuals vs sqrt(log N) mod "
            "1\topen\tspeculation",
            "GA06\terror\tWeird\tA nonvanishing rounding penalty in the leading Behrend objective is "
            "excluded by its exact loss identity.\tGR97/98; google-ai-search/IDEAS.md A3\tRetain the scope "
            "of the leading-objective estimate.\trefuted\tderived")
    replace(root / "FINDINGS.tsv",
            "GA13\tissue\tWeird\tGoogle idea #6 (twin sets) is trivial as stated: A=B gives 2 r_3(N) "
            "because a 3-AP-free set has no midpoint of its own elements. The disjoint version is "
            "nontrivial: N=24 gives 16 vs 2r_3=20 (gap 4).\tlab/out/experiments_b.json E2b\tstate "
            "disjointness; study the disjoint extremal function\topen\tcomputer-assisted",
            "GA13\tissue\tWeird\tThe transcript requires disjoint A,B of equal size m. The bounds "
            "r_3(floor(N/2)) <= m(N) <= r_3(N) settle the growth comparison. At N=24 the disjoint value "
            "gives 16 versus 2r_3=20.\tGR103; lab/out/experiments_b.json E2b\tStudy the exact finite "
            "values.\topen\tderived")
    return counts


if __name__ == "__main__":
    counts = apply(ROOT)
    print(f"Errata replay: replacements={sum(counts.values())}, files={len(counts)}")
    for name, count in sorted(counts.items()):
        print(f"  {count:3d}  {name}")
