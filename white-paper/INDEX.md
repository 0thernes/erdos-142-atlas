# Erdős #142 white-paper pack

Version 0.17.2 · 2026-12-02 · 652 findings and 169 bounds.

Research input revision `f56289e42c99f51bbeba2341ed5a3af763717bba`.

The prose combines the current atlas and 21 source appendices. Historical records are retained verbatim in the data exports. For three-term cutoffs, exact densities now reach **D = 84** (`2/7` at 27, `3/13` through 39–51, `14/65` through 52–64, `14/69` through 65–68, and `1/5` through 69–84), contributing **118 additional exact entries** across `k = 3..6` beyond Raff–Zeilberger 2009 alongside **exact zero-gap Q6 `lim UFull(N)/N = 6/13`** (`SA2ExactLimit.lean`), exact all-$k$ `SA₁` (`SAHierarchyExact.lean`), `Q10` saturation energy gap (`SaturationEnergyGap.lean`), extraspecial 2-group escape & 14-group order-16 atlas, dual all-$N$ Maker–Breaker `k = 3,4` and `M_MF(5) = 28`, and quadruple-verified `N = 104` Q9 log-concavity failure (`105` default Lean targets, `4,027` proved theorems). [Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/f56289e42c99f51bbeba2341ed5a3af763717bba/papers/suite/FRONTIER-ADDENDUM.md) · [Exact Q6 = 6/13 Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/f56289e42c99f51bbeba2341ed5a3af763717bba/lean/SA2ExactLimit.lean) · [D=69..84 Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/f56289e42c99f51bbeba2341ed5a3af763717bba/lean/Cutoff69Plateau.lean)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/f56289e42c99f51bbeba2341ed5a3af763717bba/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/f56289e42c99f51bbeba2341ed5a3af763717bba/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 316,818 | `3335350690d7de24` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 671,919 | `2c8a9ad2567c309c` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 900,248 | `e62e0f1b44a1ccb6` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 385,856 | `526163a20d21d74e` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 1,655,067 | `3af0f10003f27c20` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 378,747 | `7dc6a64ebb2d3df9` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,234,712 | `90a91e53df79c197` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 893,478 | `a1df891a2a814240` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 855,202 | `af61702278435f32` |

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
| `ERDOS_142_ATLAS.zip` | the whole pack as one archive |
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
- Appendix K — Exact values of β₃(D) through cutoff 51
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
