# Erdős #142 white-paper pack

Version 0.3.1 · 2026-12-01 · 430 findings and 106 bounds.

The prose combines the current atlas and 19 source appendices. Historical records are retained verbatim in the data exports. The exact cutoff ladder reaches 51. The scientific review presents finite proofs, independent checks and the outstanding questions at cutoff 52 and for unrestricted progressions. [Cutoff certificates](../lab/astra_prefix_density/README.md) · [Scientific review](../docs/research/SCIENTIFIC_REVIEW.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 152,335 | `d13000bd3b20b635` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 306,514 | `bc7d265a8dc9836a` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 488,858 | `9b0ceb3131d116af` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 224,099 | `ad3cf0b05c9387f5` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,931,948 | `eff0e96a7841a3df` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 218,468 | `3a67ac0057a4a555` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 709,146 | `6ccf9dd8e7db9304` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 484,168 | `1b069946f33c8abb` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 457,675 | `75f8bd0370026c49` |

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
