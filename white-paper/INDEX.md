# Erdős #142 white-paper pack

Version 0.2.0 · 2026-11-30 · 311 findings and 80 bounds.

The prose combines the current atlas and eight source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. The stronger conditioned upper bound for the actual avoidance problem is 384/1321 and its lower bound is 2/7. [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 83,830 | `f77aba3f1973048d` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 155,642 | `99f50d716b8d7586` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 278,093 | `4de3d118c5c3c03b` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 115,965 | `9cd1de49b8e8d59e` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 1,699,058 | `1ccbafd23811fd77` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 112,422 | `21f8954937230fb0` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 101,065 | `c1d11b3ff914dfdf` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 274,694 | `0353f4405a5a7ec9` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 252,881 | `37f95e7a8b85ba81` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Relative source links resolve within a checkout.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

The verified build used Python 3.14, Markdown 3.10.2, PyYAML 6.0.3, pypdf 6.13.2 and Chrome 158.0.8127.37. Install the Python packages with `python -m pip install Markdown==3.10.2 PyYAML==6.0.3 pypdf==6.13.2`. Set `CHROME_BIN` if the browser is not on a standard path. Run `python scripts/build_white_paper.py` from the repository root. A rendering failure exits with an error before replacing the previous pack.
