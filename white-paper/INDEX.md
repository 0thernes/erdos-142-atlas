# Erdős #142 white-paper pack

Version 0.12.0 · 2026-12-02 · 616 findings and 146 bounds.

Research input revision `2854e750f59fabc6f5d100325f43374464575728`.

The prose combines the current atlas and 21 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](https://github.com/0thernes/erdos-142-atlas/blob/2854e750f59fabc6f5d100325f43374464575728/lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](https://github.com/0thernes/erdos-142-atlas/blob/2854e750f59fabc6f5d100325f43374464575728/lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/2854e750f59fabc6f5d100325f43374464575728/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/2854e750f59fabc6f5d100325f43374464575728/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 278,166 | `7cbdd683f9f00b2b` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 581,166 | `bfba8f2dc8d9e2f5` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 802,268 | `9db531ebb225846a` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 356,805 | `ea8f8f4bda1a1a01` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 4,455,572 | `0d2c5c9336d731b7` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 350,446 | `04d8d1ebff55cadb` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,113,410 | `bc514394350b889b` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 795,769 | `e4b38b9031cadc11` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 759,525 | `0832f1b12b54590a` |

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
