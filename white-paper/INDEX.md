# Erdős #142 white-paper pack

Version 0.3.1 · 2026-12-01 · 429 findings and 105 bounds.

The prose combines the current atlas and 17 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](../lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 151,051 | `7d1b3f826b3f6968` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 253,236 | `d34d1e2fd8e6ec7a` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 444,237 | `aa780ef8cd34adfe` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 182,390 | `d55d68f5d09f94e7` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,494,495 | `1f3be228f4f64f13` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 177,543 | `1da04c3b0c51db9a` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 663,078 | `5c57c362dea75a32` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 439,662 | `78b1e8069b6e2317` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 411,619 | `4e20f3e8e9b06dff` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Relative source links resolve within a checkout.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

The verified build used Python 3.14, Markdown 3.10.2, PyYAML 6.0.3, pypdf 6.13.2 and Chrome 158.0.8127.37. Install the Python packages with `python -m pip install Markdown==3.10.2 PyYAML==6.0.3 pypdf==6.13.2`. Set `CHROME_BIN` if the browser is not on a standard path. Run `python scripts/build_white_paper.py` from the repository root. A rendering failure exits with an error before replacing the previous pack.


## Pack extras

| File | Role |
|---|---|
| `CHANGELOG.md` | version history of the pack |
| `HARDENING_LOG.md` | build, checks, known limits, AI disclosure |
| `LINK_STATUS.tsv` | primary-source HTTP status, fetched 2026-12-01 |
| `ERDOS_142_ATLAS.zip` | the whole pack as one archive |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |

**Appendices I–Q:** Google AI mine (I), Tsotchke fit matrix (J), beta_3(D) ladder (K),
r_3/r_j separation (L), round-2 SA hierarchy (M), opposite-regime boundary (N),
complement triples (O), multi-seat scientific review (P), cutoff-39 certificate (Q).
