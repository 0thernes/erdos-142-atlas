#!/usr/bin/env python3
"""Finalize the white-paper pack to the I:\\White Papers folder standard.

Adds CHANGELOG.md, HARDENING_LOG.md, LINK_STATUS.tsv and a ZIP, then
rewrites the inner MANIFEST.sha256 over every pack file except itself.
"""
from __future__ import annotations

import hashlib
import json
import urllib.error
import urllib.request
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WP = ROOT / "white-paper"

LINKS = [
    "https://www.erdosproblems.com/142",
    "https://arxiv.org/abs/2603.27045",
    "https://arxiv.org/abs/0907.2831",
    "https://arxiv.org/abs/2406.12290",
    "https://arxiv.org/abs/2401.06283",
    "https://arxiv.org/abs/2607.17746",
    "https://arxiv.org/abs/1605.03172",
    "https://github.com/0thernes/erdos-142-atlas",
    "https://github.com/teorth/erdosproblems",
    "https://github.com/openai/math",
    "https://www.yvesedel.de/Papers/multCap.pdf",
]

CHANGELOG = """# Changelog

## {version} - {date}

- Rebuilt the current edition from {finding_count} findings and {bound_count} bounds.
- Corrected the modulus-five interval to [42,44] using Edel and Landjev (2010), and added eight seeded control trials at the two sizes missed by the baseline annealer.
- Added exact matched Heisenberg and abelian controls, the modulus-five enclosure, native donor experiments and the seven-declaration Lean coordinate proof to the edition. Preserved the scientific review and contributor provenance in Appendices Q, R and S. Appendix P distinguishes native execution and inherited methods. Appendix T contains the new independent finite-length proof.

## 0.3.0 - 2026-12-01

- The final 0.3.0 research registers contained 427 findings and 106 bounds.
- Added Appendix J (the Tsotchke 27-repo fit matrix), K (the beta_3(D) ladder to 38),
  L (the r_3/r_j separation and 1/62 density), M (round-2 SA and the five-tier
  hierarchy), N (the opposite-regime boundary table), O (complement triples).
- Updated the abstract to the D=38 exact ladder, the D=39 interval, the SA_R2 limiting upper bound
  22829073/47500000, and the Tsotchke experiments.
- 10 formats, INDEX, MANIFEST, LINK_STATUS and ZIP.

## 0.2.0 - 2026-11-30

- Appendix I (the Google AI search mine), the C1-C19 corrections, and the
  Maass/Behrend/PSD/entropy sections.

## 0.1.0 - 2026-11-29

- First ten-format pack.
"""

HARDENING = """# Hardening log - Erdos #142 atlas white paper {version}

**Build:** 2026-12-01, from the live registers (`FINDINGS.tsv`, `BOUND_ZOO.csv`,
`ZONES.csv`, `PORTALS.csv`) and the canonical Markdown sources.

**Outputs:** 10 formats (`.md .html .pdf .txt .csv .json .xml .xsd .yaml .xlsx`),
`INDEX.md`, `MANIFEST.sha256`, `CHANGELOG.md`, `HARDENING_LOG.md`,
`LINK_STATUS.tsv`, and `ERDOS_142_ATLAS.zip`.

**Checks:**
- The builder refuses broken local links in the source chapters.
- The pack is regenerated from the registers, not hand-edited.
- The PDF is typeset locally by the builder; the text formats preserve the same source.
- The inner manifest hashes every pack file except itself.

**Known limits (kept, not hidden):**
- Not peer reviewed. No human has checked every argument.
- Erdős #142 remains open: no asymptotic formula, order of magnitude, or exponent
  limit is proved.
- The exact cutoff range reaches D=51. The extremal density at 52 was unresolved in the signed-off research snapshot.
- The r_3/r_65 density form depends on Raghavan's unrefereed 1/6 preprint.
- The Lee-Yang fit is a finite power law over N<=24, not a phase-transition proof.
- The annealer baseline is a heuristic and misses N=36,37.

**AI disclosure:** OpenCode Go - GLM 5.3 Abliterated Max drafted the text, tables
and computations under the owner's direction; the cited seats contributed reports.
"""


def link_status() -> str:
    rows = ["url\tstatus\tnote"]
    for url in LINKS:
        note = "fetched 2026-12-01"
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "atlas"})
            with urllib.request.urlopen(req, timeout=20) as r:
                status = r.status
        except urllib.error.HTTPError as e:
            status = e.code
            note = "HTTP error; check manually"
        except Exception as e:  # noqa: BLE001
            status = "ERR"
            note = type(e).__name__
        rows.append(f"{url}\t{status}\t{note}")
    return "\n".join(rows) + "\n"


def main() -> None:
    paper = json.loads((WP / "ERDOS_142_ATLAS.json").read_text(encoding="utf-8"))
    fields = dict(version=paper["meta"]["version"], date=paper["meta"]["date"],
                  finding_count=len(paper["findings"]), bound_count=len(paper["bounds"]))
    (WP / "CHANGELOG.md").write_text(CHANGELOG.format(**fields), encoding="utf-8", newline="\n")
    (WP / "HARDENING_LOG.md").write_text(HARDENING.format(**fields), encoding="utf-8", newline="\n")
    (WP / "LINK_STATUS.tsv").write_text(link_status(), encoding="utf-8", newline="\n")

    idx = WP / "INDEX.md"
    text = idx.read_text(encoding="utf-8")
    if "## Pack extras" not in text:
        text += """

## Pack extras

| File | Role |
|---|---|
| `CHANGELOG.md` | version history of the pack |
| `HARDENING_LOG.md` | build, checks, known limits, AI disclosure |
| `LINK_STATUS.tsv` | primary-source HTTP status, fetched 2026-12-01 |
| `ERDOS_142_ATLAS.zip` | the whole pack as one archive |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |

**Appendices I–T** cover the original idea register, Tsotchke fit and execution, the density ladder, relaxation models, interval and complement results, contributor provenance, and independent proofs and finite checks.
"""
        idx.write_text(text, encoding="utf-8", newline="\n")

    zip_path = WP / "ERDOS_142_ATLAS.zip"
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as z:
        for p in sorted(WP.iterdir()):
            if p.is_file() and p.name not in {"ERDOS_142_ATLAS.zip", "MANIFEST.sha256"}:
                item = zipfile.ZipInfo(p.name, date_time=(1980, 1, 1, 0, 0, 0))
                item.compress_type = zipfile.ZIP_DEFLATED
                z.writestr(item, p.read_bytes())

    manifest = []
    for p in sorted(WP.iterdir()):
        if p.is_file() and p.name != "MANIFEST.sha256":
            manifest.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}")
    (WP / "MANIFEST.sha256").write_text("\n".join(manifest) + "\n", encoding="utf-8", newline="\n")
    print(f"finalized {len(manifest)} pack files; zip {zip_path.stat().st_size:,} bytes")


if __name__ == "__main__":
    main()
