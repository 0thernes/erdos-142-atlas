# Erdős #142 white-paper pack

Version 0.14.0 · 2026-12-02 · 625 findings and 151 bounds.

Research input revision `746301a0aa7c41e8d19c72f0148828fbc23780f2`.

The prose combines the current atlas and 21 source appendices. Historical records are retained verbatim in the data exports. Exact bounded-difference densities now reach D = 64 for k = 3 (14/65 across 52–64, sharp intercept 466), D = 34 for k = 4 (2/5 across 27–34, sharp intercept 32), and D = 24 for k = 5 (tightened to [5/9, 3/5] across 25–26, sharp intercept 38, zero checkpoints) — 92 exact entries beyond Raff and Zeilberger (2009) — alongside self-contained α₄(H₅) = m₃(AG(3,5)) = 42, the 5-kernel all-round linear Sherali–Adams barrier SA_t(H₃(N)) ≥ 2(t+1)/(t²+3t+3) N (settling the linear SA half of Q7 and bounding lim U(N)/N ∈ [6/13, 0.47450945]), unconditional Lean P5.7 + β₃(1..18), and default-CI Lean exact r₃(0..49). [Three-term 52–64 proof](https://github.com/0thernes/erdos-142-atlas/blob/746301a0aa7c41e8d19c72f0148828fbc23780f2/lab/cutoff52-64/README.md) · [Four-term 27–34 proof](https://github.com/0thernes/erdos-142-atlas/blob/746301a0aa7c41e8d19c72f0148828fbc23780f2/lab/cutoff27-34/README.md) · [H₅ = 42 proof](https://github.com/0thernes/erdos-142-atlas/blob/746301a0aa7c41e8d19c72f0148828fbc23780f2/lab/heisenberg_h5/README.md) · [All-round SA_t barrier](https://github.com/0thernes/erdos-142-atlas/blob/746301a0aa7c41e8d19c72f0148828fbc23780f2/lean/SheraliAdamsBarrier.lean)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/746301a0aa7c41e8d19c72f0148828fbc23780f2/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/746301a0aa7c41e8d19c72f0148828fbc23780f2/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 288,355 | `a5c04de0bd827c5d` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 600,252 | `36107d6f9e7b2186` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 822,934 | `1d92077cc7bf3b97` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 360,858 | `bb17d6633f3e6b59` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 4,678,673 | `3bc759a13a46487f` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 354,429 | `560cd074968d0dfd` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,139,510 | `fccc04ecaacd70a1` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 816,368 | `917584513592355c` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 779,590 | `0784786a01203425` |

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
