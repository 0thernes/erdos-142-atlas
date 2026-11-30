# Erdős #142 white-paper pack

Version 0.3.0 · 2026-12-01 · 427 findings and 106 bounds.

The prose combines the current atlas and 16 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. The stronger conditioned upper bound for the actual avoidance problem is 384/1321 and its lower bound is 2/7. [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 151,247 | `9e0175c5e2f20e56` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 252,429 | `740193edfab38a76` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 439,431 | `50808cd2c1c359df` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 176,548 | `b749106283648bf3` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,642,164 | `2bc06c31b51b495f` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 171,067 | `73f9cf3ee8fc4fe6` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 657,623 | `e848a53294b2b58a` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 434,922 | `995541aab33e9a79` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 406,908 | `9d3a60ed0d489cfa` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Relative source links resolve within a checkout.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

The verified build used Python 3.14, Markdown 3.10.2, PyYAML 6.0.3, pypdf 6.13.2 and Chrome 158.0.8127.37. Install the Python packages with `python -m pip install Markdown==3.10.2 PyYAML==6.0.3 pypdf==6.13.2`. Set `CHROME_BIN` if the browser is not on a standard path. Run `python scripts/build_white_paper.py` from the repository root. A rendering failure exits with an error before replacing the previous pack.
