# Erdős #142 white-paper pack

Version 0.3.1 · 2026-12-01 · 430 findings and 106 bounds.

The prose combines the current atlas and 19 source appendices. Historical records are retained verbatim in the data exports. The exact cutoff ladder reaches 51. The scientific review presents finite proofs, independent checks and the outstanding questions at cutoff 52 and for unrestricted progressions. [Cutoff certificates](../lab/astra_prefix_density/README.md) · [Scientific review](../docs/research/SCIENTIFIC_REVIEW.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 152,335 | `d13000bd3b20b635` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 309,598 | `c61a82c24ae3bc8d` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 491,628 | `4736b4c940557851` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 226,857 | `3cee5fc842d7c1b2` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,946,466 | `51cb95bdedea6da1` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 221,198 | `e7fb21b5ca4a53ca` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 712,141 | `3f3333f2925f913d` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 486,926 | `87a977a7ec97e4d4` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 460,558 | `7f8308438abcdf6f` |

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
