# Erdős #142 white-paper pack

Version 0.3.0 · 2026-12-01 · 426 findings and 104 bounds.

The prose combines the current atlas and 16 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. The stronger conditioned upper bound for the actual avoidance problem is 384/1321 and its lower bound is 2/7. [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 150,264 | `2209127bd64c9041` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 252,429 | `740193edfab38a76` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 436,896 | `e8484e05ddfa871d` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 176,548 | `b749106283648bf3` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,642,164 | `2bc06c31b51b495f` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 171,067 | `73f9cf3ee8fc4fe6` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 653,924 | `e83550f5e3af8163` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 432,373 | `0f23fbb71c5376cc` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 404,572 | `07a7cf07059500f8` |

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

**Appendices I-O:** Google AI mine (I), Tsotchke fit matrix (J), beta_3(D) ladder (K),
r_3/r_j separation (L), round-2 SA hierarchy (M), opposite-regime boundary (N),
complement triples (O).
