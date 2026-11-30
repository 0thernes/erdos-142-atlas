# Erdős #142 white-paper pack

Version 0.2.0 · 2026-11-30 · 414 findings and 100 bounds.

The prose combines the current atlas and 9 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. The stronger conditioned upper bound for the actual avoidance problem is 384/1321 and its lower bound is 2/7. [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 141,912 | `ccff9ebe93c5eb9e` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 177,686 | `c827526a40a89f3f` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 381,549 | `3e25495110fc5b60` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 134,028 | `907345cbf34eef20` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 1,894,663 | `3090eb1dfc3aa63c` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 129,995 | `dc36cdcafa1e8b67` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 590,457 | `899da2daa1a436a6` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 377,301 | `39681703b45af44b` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 348,383 | `727298f2ffd704ea` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Relative source links resolve within a checkout.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

The verified build used Python 3.14, Markdown 3.10.2, PyYAML 6.0.3, pypdf 6.13.2 and Chrome 158.0.8127.37. Install the Python packages with `python -m pip install Markdown==3.10.2 PyYAML==6.0.3 pypdf==6.13.2`. Set `CHROME_BIN` if the browser is not on a standard path. Run `python scripts/build_white_paper.py` from the repository root. A rendering failure exits with an error before replacing the previous pack.
