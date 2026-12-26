# Erdős #142 white-paper pack

Version 0.29.0 · 2026-12-26 · 907 findings and 337 bounds.

Research input revision `01115d29a8b13603bfa80ed0b2f6365016a4c672`.

The prose combines the current atlas and 22 source appendices. Historical records are retained verbatim in the data exports. The exact bounded-difference tables reach cutoffs **84, 34, 24, 11** for progression lengths 3, 4, 5 and 6, respectively. This gives **118 additional entries** beyond Raff and Zeilberger’s 2009 printed table. A [period-89 construction and a finite exclusion](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lab/dflow17/README.md) give density 58/89 for six terms at cutoff 11. The exclusion uses a computer search. Lean verifies the witness and the reduction to that search. The unrestricted asymptotic question remains open.

[Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/suite/FRONTIER-ADDENDUM.md) · [Four-Pillar Gold Standard Preprint](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/papers/four-pillar-frontier/four_pillar_frontier.pdf) · [Exact Q6 6/13 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/SA2ExactSixThirteenths.lean) · [D=69..84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/lean/Cutoff69Plateau.lean)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/01115d29a8b13603bfa80ed0b2f6365016a4c672/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 539,800 | `1014bab8efc91a9d` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 916,994 | `6114a889e823aea9` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 1,501,265 | `9f3fb451534342c5` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 503,965 | `6e22e3dc527bf8fa` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,117,785 | `2b52cd78962c4900` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 495,625 | `a1bc187714ecff59` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 2,003,080 | `9f095378358723dc` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 1,494,317 | `fbfa622197926c4f` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 1,436,413 | `1185addebe708ee2` |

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
