# Erdős #142 white-paper pack

Version 0.27.0 · 2026-12-15 · 901 findings and 335 bounds.

Research input revision `fd40b42b528010bb9bb604169b3c6ce108a0adb2`.

The prose combines the current atlas and 22 source appendices. Historical records are retained verbatim in the data exports. The exact bounded-difference tables reach cutoffs **84, 34, 24, 11** for progression lengths 3, 4, 5 and 6, respectively. This gives **118 additional entries** beyond Raff and Zeilberger’s 2009 printed table. A [period-89 construction and a finite exclusion](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/lab/dflow17/README.md) give density 58/89 for six terms at cutoff 11. The exclusion uses a computer search. Lean verifies the witness and the reduction to that search. The unrestricted asymptotic question remains open.

[Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/papers/suite/FRONTIER-ADDENDUM.md) · [Four-Pillar Gold Standard Preprint](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/papers/four-pillar-frontier/four_pillar_frontier.pdf) · [Exact Q6 6/13 Lean](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/lean/SA2ExactSixThirteenths.lean) · [D=69..84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/lean/Cutoff69Plateau.lean)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/fd40b42b528010bb9bb604169b3c6ce108a0adb2/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 536,774 | `0d0548a19458729d` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 925,400 | `f8a641b6b0380b69` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 1,491,180 | `75d1d6144a4744ec` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 499,882 | `e7a0d80eb5a57c3d` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,116,945 | `3482b4253c34b350` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 491,502 | `e62e24b6f7410144` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,989,628 | `367ac29312acdcc2` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 1,484,272 | `e57d2dc8c270b520` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 1,426,801 | `81b9aa22978c6d88` |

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
- Appendix V — December 14–15, 2026 World-Record Breakthroughs & Frontier Closures
