# Erdős #142 white-paper pack

Version 0.3.3 · 2026-12-01 · 443 findings and 110 bounds.

The prose combines the current atlas and 20 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/main/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 158,381 | `4476b277fc6794f0` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 320,500 | `5c4b7d9c194fa6a4` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 516,982 | `b01058e1df2db9bd` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 242,563 | `26db9f213fa9bb8a` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,826,276 | `44ed569157744054` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 237,528 | `4daf75a6430af0bb` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 744,425 | `e2d51f09dd3319cf` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 512,185 | `8ef16628537fb6dc` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 484,901 | `37e8314aa81feb10` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Source links resolve to GitHub when the pack is opened from disk.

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

**Appendices I–T** cover the original idea register, Tsotchke fit and execution, the density ladder, relaxation models, interval and complement results, contributor provenance, and independent proofs and finite checks.
