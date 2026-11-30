# Erdős #142 white-paper pack

Version 0.2.0 · 2026-11-30 · 387 findings and 96 bounds.

The prose combines the current atlas and eight source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. The stronger conditioned upper bound for the actual avoidance problem is 384/1321 and its lower bound is 2/7. [Scalar and conditioned certificates](../lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](../FINDINGS.tsv) · [Bounds source](../BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 126,594 | `774b196343ee910a` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 171,691 | `c7815ec01ec8cc9d` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 353,925 | `6b40fdb29753e0be` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 128,874 | `24a54dd75effcadd` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 1,845,386 | `b15aaac819d5117a` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 124,987 | `c5a35d2b779a4e6c` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 550,687 | `b3204b6bd966b96e` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 349,913 | `2d783c8d687f7643` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 322,676 | `94f3b2ac6bc5b14e` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Relative source links resolve within a checkout.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

The verified build used Python 3.14, Markdown 3.10.2, PyYAML 6.0.3, pypdf 6.13.2 and Chrome 158.0.8127.37. Install the Python packages with `python -m pip install Markdown==3.10.2 PyYAML==6.0.3 pypdf==6.13.2`. Set `CHROME_BIN` if the browser is not on a standard path. Run `python scripts/build_white_paper.py` from the repository root. A rendering failure exits with an error before replacing the previous pack.
