# Erdős #142 white-paper pack

Version 0.19.10 · 2026-12-03 · 668 findings and 181 bounds.

Research input revision `14282164397da1e5e30a3ae3b0ffc1e7f378b2be`.

The prose combines the current atlas and 21 source appendices. Historical records are retained verbatim in the data exports. Highlights include exact bounded-difference densities through **D = 84** (`118` additional entries beyond Raff–Zeilberger 2009), **dual zero-gap Q6 closures `lim UFull(N)/N = 6/13`** (`SA2ExactLimit.lean`, `SA2ExactSixThirteenths.lean`), exact all-$k$ `SA₁` and universal Rook-Placement SA limits (`RookFolnerSA.lean`), first pure-kernel `L₃⁺(ℤ₁₃) < L₂⁺(ℤ₁₃)` separation (`92×92` integer Cholesky in `Lasserre3CyclicSOS.lean`) and all-$N$ `L₂(H₃(N)) ≥ N^{2/3}/2` + cyclic `p = 5..37`/`p = 41` gap (`lab/neon_spectral_sos/`), complete **11/11 order-64 abelian optima in Lean** (`Order64AbelianComplete.lean` + 345/345 LRAT), **5-group Order-64 Commutator Rigidity Staircase** (`36,36,36,34,32` + `Q₈ × Q₈ = 28`, 112,319-step Binary-Totalizer LRAT in `Order64CommutatorStaircase.lean`), infinite non-abelian `D_{2n}/Q_{4n}/E_d^±` and order-16/32 atlases, sub-$N^{4/5}$ prime-base saturation `s₅(43^t) ≤ 20^t` + exact `s₄(1..46)` (`SaturationK4Exact.lean` + 30/30 CaDiCaL LRAT), general $k$-AP Erdős–Selfridge + `M_MF(5) = 28` + 5-kernel Avoider–Enforcer $k$-AP parity oscillations (`AvoiderEnforcerOscillation.lean`), and quadruple-verified `N = 104` Q9 log-concavity failure (`325` Lean files, `313` proved-tier, `126` default targets, `5,619` proved-tier theorems, `411 + 43` audited axioms). [Frontier addendum](https://github.com/0thernes/erdos-142-atlas/blob/14282164397da1e5e30a3ae3b0ffc1e7f378b2be/papers/suite/FRONTIER-ADDENDUM.md) · [Four-Pillar Gold Standard Preprint](https://github.com/0thernes/erdos-142-atlas/blob/14282164397da1e5e30a3ae3b0ffc1e7f378b2be/papers/four-pillar-frontier/four_pillar_frontier.pdf) · [Exact Q6 6/13 Lean](https://github.com/0thernes/erdos-142-atlas/blob/14282164397da1e5e30a3ae3b0ffc1e7f378b2be/lean/SA2ExactSixThirteenths.lean) · [D=69..84 Lean](https://github.com/0thernes/erdos-142-atlas/blob/14282164397da1e5e30a3ae3b0ffc1e7f378b2be/lean/Cutoff69Plateau.lean)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/14282164397da1e5e30a3ae3b0ffc1e7f378b2be/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/14282164397da1e5e30a3ae3b0ffc1e7f378b2be/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 334,772 | `0540be923af6e1f2` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 719,404 | `3237bd10d1154448` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 950,431 | `4af28b242204c2cf` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 401,425 | `ec706d2f2a480a3e` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 1,751,711 | `b9dd0d1753b54d78` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 393,950 | `15e9843735e20ccc` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 1,296,050 | `5c33eb517dc15489` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 943,877 | `1910db477d81be42` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 904,433 | `9fd9d709b56584fb` |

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
