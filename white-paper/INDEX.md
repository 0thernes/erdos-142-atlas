# Erdős #142 white-paper pack

Version 0.8.0 · 2026-12-01 · 588 findings and 139 bounds.

Research input revision `f57cf7a96d277a8c3c2c43fd3edaa8e761f44fb0`.

The prose combines the current atlas and 21 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](https://github.com/0thernes/erdos-142-atlas/blob/f57cf7a96d277a8c3c2c43fd3edaa8e761f44fb0/lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](https://github.com/0thernes/erdos-142-atlas/blob/f57cf7a96d277a8c3c2c43fd3edaa8e761f44fb0/lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/f57cf7a96d277a8c3c2c43fd3edaa8e761f44fb0/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/f57cf7a96d277a8c3c2c43fd3edaa8e761f44fb0/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 254,080 | `7fa96355d522c6ed` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 580,059 | `c36ad7b02cdf41ae` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 766,990 | `0c627dff59054b54` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 355,931 | `27ee36b987bf0316` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 4,441,534 | `c90068e2a48a7a9d` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 349,606 | `0f48734e936f1aef` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,064,369 | `58ea29d79757fb5b` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 760,650 | `a63db152a36583b2` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 726,387 | `8ab8198d5d1e00b4` |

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
