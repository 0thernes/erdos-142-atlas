#!/usr/bin/env python3
"""Refresh the link observations and finalize the existing academic edition in this checkout.

The ten format files, extras, ZIP and inner manifest are verified in staging before publication.
"""
from __future__ import annotations

import csv
import hashlib
import json
from datetime import datetime, timezone
import urllib.error
import urllib.request
import zipfile
from pathlib import Path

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

- This edition draws on {finding_count} findings and {bound_count} bounds from the canonical registers. [Atlas release history](https://github.com/0thernes/erdos-142-atlas/blob/main/CHANGELOG.md).

## Archived research editions, 2026-12-01

The paper version can span several research snapshots. Each index below names the counts printed in that particular edition.

| Paper version | Findings | Bounds | Archived index |
|---|---:|---:|---|
| 0.6.0 | 566 | 126 | [11830641](https://github.com/0thernes/erdos-142-atlas/blob/11830641e04ad25ba3b29be70471ec08a213576e/white-paper/INDEX.md) |
| 0.5.0 | 553 | 126 | [9e891757](https://github.com/0thernes/erdos-142-atlas/blob/9e891757618ebbf5232ceabf611d52ecddccb169/white-paper/INDEX.md) |
| 0.5.0 | 526 | 122 | [533d29f9](https://github.com/0thernes/erdos-142-atlas/blob/533d29f9e8cddf27b383892f8f996ceae5ad2ebb/white-paper/INDEX.md) |
| 0.4.0 | 516 | 121 | [0fe7b432](https://github.com/0thernes/erdos-142-atlas/blob/0fe7b432fa00b67fc1c642225f01453434a17742/white-paper/INDEX.md) |

## 0.3.6 - 2026-12-01

- The preceding academic edition contained 485 findings and 115 bounds.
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

HARDENING = """# Hardening log — Erdős #142 atlas white paper {version}

**Edition date:** {date}, from the release citation. The paper uses the canonical atlas, appendices, findings register and bounds register.

**Outputs:** 10 formats (`.md .html .pdf .txt .csv .json .xml .xsd .yaml .xlsx`),
`INDEX.md`, `MANIFEST.sha256`, `CHANGELOG.md`, `HARDENING_LOG.md`,
`LINK_STATUS.tsv`, and `ERDOS_142_ATLAS.zip`.

**Checks:**
- The builder refuses broken local links in the source chapters.
- The verifier compares the edition metadata, abstract, chapters, citation targets and registers with the identified research inputs. The Markdown and index give the Git revision for pinned editions.
- The PDF is typeset locally by the builder; the text formats preserve the same source.
- The verifier compares every uncompressed ZIP member with the corresponding file. The inner manifest hashes all other files in the pack.

**Known limits (kept, not hidden):**
- Not peer reviewed. No human has checked every argument.
- Erdős #142 remains open: no asymptotic formula, order of magnitude, or exponent
  limit is proved.
- The three-term cutoff density is known exactly through 84 (`β_3(52..64)=14/65`, `β_3(65..68)=14/69`, `β_3(69..84)=1/5`); the next open cutoffs are `D=85` ($k=3$), `D=35` ($k=4$), narrowing `[5/9, 3/5]` at `D=25..26` ($k=5$), and `D=11` (`[13/20, 15/23]`, $k=6$).
- The r_3/r_65 density form depends on Raghavan's unrefereed 1/6 preprint; fixed-level Lasserre/SDP blindness (`Q7`) and `r_3(212) ∈ {{43, 44}}` (`Q12`) remain open.
- The Lee–Yang fit describes a finite power law for N ≤ 24. A phase-transition interpretation remains unproved.
- The annealer baseline is a heuristic and misses N=36,37.

**AI disclosure:** Alexander S. Donahue directed the collaboration. The cited contributions include
exposition, formal proofs, computations, certificates and independent reviews.
"""


def link_status(cached: Path | None) -> str:
    if cached is not None and cached.is_file():
        text = cached.read_text(encoding="utf-8")
        rows = list(csv.reader(text.splitlines(), delimiter="\t"))
        if (rows and rows[0] == ["url", "status", "note"]
                and all(len(row) == 3 and all(row) for row in rows[1:])
                and [row[0] for row in rows[1:]] == LINKS):
            return text

    rows = ["url\tstatus\tnote"]
    for url in LINKS:
        observed = datetime.now(timezone.utc).date().isoformat()
        note = f"fetched {observed} UTC"
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "atlas"})
            with urllib.request.urlopen(req, timeout=20) as r:
                status = r.status
        except urllib.error.HTTPError as e:
            status = e.code
            note = f"HTTP error on {observed} UTC"
        except Exception as e:  # noqa: BLE001
            status = "ERR"
            note = f"{type(e).__name__} on {observed} UTC"
        rows.append(f"{url}\t{status}\t{note}")
    return "\n".join(rows) + "\n"


def appendix_index(sections: list[dict]) -> str:
    headings = [section["heading"] for section in sections if section["heading"].startswith("Appendix ")]
    return "\n".join(f"- {heading}" for heading in headings)


def finalize(pack: Path, *, cached_links: Path | None, source_root: Path) -> None:
    # Include the reader's guide and distribution terms in the detached archive.
    for name, source in (("README.md", source_root / "white-paper" / "README.md"),
                         ("LICENSE", source_root / "LICENSE"), ("NOTICE", source_root / "NOTICE")):
        (pack / name).write_bytes(source.read_bytes())
    paper = json.loads((pack / "ERDOS_142_ATLAS.json").read_text(encoding="utf-8"))
    fields = dict(version=paper["meta"]["version"], date=paper["meta"]["date"],
                  finding_count=len(paper["findings"]), bound_count=len(paper["bounds"]))
    (pack / "CHANGELOG.md").write_text(CHANGELOG.format(**fields), encoding="utf-8", newline="\n")
    (pack / "HARDENING_LOG.md").write_text(HARDENING.format(**fields), encoding="utf-8", newline="\n")
    (pack / "LINK_STATUS.tsv").write_text(link_status(cached_links), encoding="utf-8", newline="\n")

    idx = pack / "INDEX.md"
    text = idx.read_text(encoding="utf-8")
    text = text.split("\n## Pack extras\n", 1)[0].rstrip() + """

## Pack extras

| File | Role |
|---|---|
| `CHANGELOG.md` | version history of the pack |
| `HARDENING_LOG.md` | build, checks, known limits, AI disclosure |
| `LINK_STATUS.tsv` | HTTP observations for the listed sources, dated by row |
| `README.md` | reader's guide and reproduction instructions |
| `LICENSE` and `NOTICE` | repository licence, attribution, and third-party terms |
| `ERDOS_142_ATLAS.zip` | the whole pack as one archive |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |

## Appendices in this edition

"""
    text += appendix_index(paper["sections"]) + "\n"
    idx.write_text(text, encoding="utf-8", newline="\n")

    zip_path = pack / "ERDOS_142_ATLAS.zip"
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as z:
        for p in sorted(pack.iterdir()):
            if p.is_file() and p.name not in {"ERDOS_142_ATLAS.zip", "MANIFEST.sha256"}:
                item = zipfile.ZipInfo(p.name, date_time=(1980, 1, 1, 0, 0, 0))
                item.compress_type = zipfile.ZIP_DEFLATED
                z.writestr(item, p.read_bytes())

    manifest = []
    for p in sorted(pack.iterdir()):
        if p.is_file() and p.name != "MANIFEST.sha256":
            manifest.append(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}")
    (pack / "MANIFEST.sha256").write_text("\n".join(manifest) + "\n", encoding="utf-8", newline="\n")
    print(f"finalized {len(manifest)} pack files; zip {zip_path.stat().st_size:,} bytes")


if __name__ == "__main__":
    from build_white_paper import publish_pack
    publish_pack(rebuild=False, refresh_links=True)
