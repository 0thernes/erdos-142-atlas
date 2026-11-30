# Erdős #142 white-paper pack

Version 0.3.1 · 2026-12-01 · 437 findings and 108 bounds.

The prose combines the current atlas and 19 source appendices. Historical records are retained verbatim in the data exports. The exact cutoff ladder reaches 51. The scientific review presents finite proofs, independent checks and the outstanding questions at cutoff 52 and for unrestricted progressions. [Cutoff certificates](../lab/astra_prefix_density/README.md) · [Scientific review](../docs/research/SCIENTIFIC_REVIEW.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 155,840 | `bcf1d27b675552b5` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 310,737 | `489c39a6d6943595` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 498,018 | `6f870db67af6c4c1` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 227,935 | `669ccac5987b277b` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,951,078 | `d65cec731d492b7c` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 222,272 | `e98abbbe54cc9688` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 722,070 | `ebb83773838b807c` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 493,281 | `05c6868142e4a177` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 466,311 | `1015dc2f8064b742` |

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

**Appendices I–S** cover the original idea register, Tsotchke fit and execution, the density ladder, relaxation models, interval and complement results, contributor provenance, and independent proofs and finite checks.
