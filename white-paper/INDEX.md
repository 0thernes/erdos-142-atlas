# Erdős #142 white-paper pack

Version 0.28.0 · 2026-12-26 · 902 findings and 335 bounds.

Research input revision `739ebfcf67538db25121adcb5e361ac2beedf4ec`.

The prose combines the current atlas and 22 source appendices. Historical records are retained verbatim in the data exports. The exact bounded-difference tables reach cutoffs **84, 34, 24, 11** for progression lengths 3, 4, 5 and 6, respectively. This gives **118 additional entries** beyond Raff and Zeilberger’s 2009 printed table. A [period-89 construction and a finite exclusion](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/lab/dflow17/README.md) give density 58/89 for six terms at cutoff 11. The exclusion uses a computer search. Lean verifies the witness and the reduction to that search. The unrestricted asymptotic question remains open.

[Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/papers/suite/FRONTIER-ADDENDUM.md) · [Four-Pillar Gold Standard Preprint](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/papers/four-pillar-frontier/four_pillar_frontier.pdf) · [Exact Q6 6/13 Lean](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/lean/SA2ExactSixThirteenths.lean) · [D=69..84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/lean/Cutoff69Plateau.lean)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/739ebfcf67538db25121adcb5e361ac2beedf4ec/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 538,095 | `07c420c572d69d33` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 915,670 | `6cc8ee9868b03159` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 1,497,050 | `1dad03cf4f512172` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 503,070 | `f0583c61dfadce55` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,115,279 | `d6ba8128ba32b1ec` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 494,734 | `bc51e33d6d9361f9` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,996,141 | `e56dec262aeb13a9` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 1,490,144 | `5bfde04849e83673` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 1,432,746 | `2ae7f16f034f3c18` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Source links resolve to GitHub when the pack is opened from disk.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

Install the hash-locked publication requirements and set `CHROME_BIN` to a Chromium, Chrome or Edge executable if needed. With the research inputs committed, run `python scripts/build_white_paper.py --source-ref HEAD`. The verifier reads those inputs at the recorded revision. Add `--strict-current` to the verification command to require the live inputs to match. Link-check dates appear in `LINK_STATUS.tsv`.

## Pack extras

| File | Role |
|---|---|
| `CHANGELOG.md` | version history of the pack |
| `HARDENING_LOG.md` | build, checks, known limits, AI disclosure |
| `LINK_STATUS.tsv` | HTTP observations for the listed sources, dated by row |
| `README.md` | reader's guide and reproduction instructions |
| `LICENSE` and `NOTICE` | repository licence, attribution, and third-party terms |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |

## Appendices in this edition

- Appendix A — Hypotheses (T1–T5, O-C1, D1/D2, E1, S1, N1/N2)
- Appendix B — Programs and value of information
- Appendix C — Cross-model register and the state-space identity
- Appendix D — Formalisation audit and the P10 Lean artifact
- Appendix E — Myths and corrections
- Appendix F — Corecursive deduplication
- Appendix G — The self-model
- Appendix H — Source spine
- Appendix I — The Google AI search mine (fidelity, leads, cautions)
- Appendix J — The Tsotchke stack: 27 repos and the #142 fit matrix
- Appendix K — Exact values of β₃(D) through cutoff 84 and doubling ratios
- Appendix L — Ratios of progression-free maxima at different lengths
- Appendix M — Round-2 SA and the five-tier hierarchy
- Appendix N — The opposite-regime boundary table
- Appendix O — Complement triples at maximum sets
- Appendix P — The new certificate, donor experiments and open questions
- Appendix Q — Certified densities, coefficient tails and errata
- Appendix R — Tsotchke repositories, execution and mathematical controls
- Appendix S — Contributor evidence and reproducibility
- Appendix T — Proof of the thirteen-cutoff plateau
- Appendix U — Frontier results, primary benchmarks and contributor evidence
- Appendix V — December 14–15, 2026 dated candidates and frontier closures
