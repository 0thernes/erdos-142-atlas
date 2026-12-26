# Erdős #142 Atlas white paper

Build from a checkout of [the Atlas](https://github.com/0thernes/erdos-142-atlas). The manifest pins the research inputs. The separate [triangular criterion](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/triangle_criterion) and [signed interpolation](https://github.com/0thernes/erdos-142-atlas/tree/main/lab/one_sided) studies include their own paper and replay instructions.

## Contents

| File | Role |
|---|---|
| `ERDOS_142_ATLAS.md` | the readable paper |
| `.html .pdf .txt` | rendered and plain-text exports |
| `.csv .json .xml .xsd .yaml .xlsx` | machine-readable registers and schema |
| `INDEX.md` | table of contents and format list |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |
| `CHANGELOG.md` | version history |
| `HARDENING_LOG.md` | build checks, limits, AI disclosure |
| `LINK_STATUS.tsv` | primary-source HTTP status |
| `LICENSE`, `NOTICE` | distribution terms, source credits, and third-party exceptions |
| `README.md` | this file |

The repository's original work uses Apache-2.0 from v0.4.0. Sequence data taken from The Online Encyclopedia of Integer Sequences and adaptations retain CC BY-SA 4.0. The accompanying NOTICE identifies the data and other third-party materials. [OEIS](https://oeis.org/) · [OEIS End-User License Agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement)

## Appendices

- **A–H:** hypotheses, programs, cross-model register, formalisation audit, myths, dedupe, self-model, sources.
- **I:** the Google AI search mine.
- **J:** the Tsotchke 27-repo fit matrix.
- **K:** the historical `β₃(D)` ladder through D=51 (extended through D=84 for k=3, D=34 for k=4, D=24 with 5/9 ≤ β₅(25..26) ≤ 3/5 for k=5, and D=10 with 13/20 ≤ β₆(11) ≤ 15/23 for k=6 in Appendix U).
- **L:** the `r₃/r_j` separation and the 1/62 density.
- **M:** round-2 Sherali–Adams and the five-tier hierarchy.
- **N:** the opposite-regime boundary table.
- **O:** complement triples at maximum sets.
- **P:** the Tsotchke bridge (five live results).
- **Q–T:** scientific review and errata, the broader donor inventory, contributor provenance, and the upper and lower proofs for the cutoff plateau.
- **U** compares the frontier results against primary benchmarks and records the evidence for each contributor’s work. [Complete appendix list](INDEX.md#appendices-in-this-edition)

## Rebuild

The paper records the Git commit of its research inputs in the Markdown, the index and the structured metadata. To cite the distributed files, also record the commit containing this directory and its `MANIFEST.sha256`. Different commits can share the version printed in `CITATION.cff`. The five-paper release has its own build revision and corrections. [Series erratum](https://github.com/0thernes/erdos-142-atlas/blob/main/papers/suite/ERRATA-v0.4.0.md)

From the repository root, regenerate the tables and commit the research inputs before building. With the hash-locked publication dependencies and a Chromium-based browser installed, run

```powershell
python -B scripts/build_white_paper.py --source-ref HEAD
python -B scripts/verify_academic_pack.py . --strict-current
```

The builder renders ten formats and verifies the individual files before publication. The [previous archive](history/893e2a61c8d2/ERDOS_142_ATLAS.zip) preserves the earlier edition byte for byte. It is outside the current edition and its inner manifest. It reads the findings, bounds, abstract and chapters from the recorded revision. To verify an older release from a full-history clone, run `python -B scripts/verify_academic_pack.py . --pack PATH_TO_EDITION --require-zip`. The report lists any differences between the recorded inputs and the current checkout. The verifier compares citation destinations, file digests and distribution terms. Legacy archives also receive a byte comparison of every member. Use `--refresh-links` with the builder to collect fresh HTTP observations.
