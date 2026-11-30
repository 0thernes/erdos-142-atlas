# Erdős #142 white-paper pack

Version 0.3.0 · 2026-12-01 · 427 findings and 106 bounds.

The prose combines the current atlas and 16 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. The stronger conditioned upper bound for the actual avoidance problem is 384/1321 and its lower bound is 2/7. [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 151,247 | `9e0175c5e2f20e56` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 253,420 | `bbb1acf2b341323f` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 440,245 | `8373ada9fcab93ca` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 177,358 | `b0a3a0d6c1fc2824` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,650,261 | `4020008be50e3d56` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 171,855 | `9af62d3d689451bd` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 658,433 | `348fd17f63742cde` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 435,732 | `1a59224977dff7f7` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 407,770 | `7ecd778dbbcebc0f` |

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
