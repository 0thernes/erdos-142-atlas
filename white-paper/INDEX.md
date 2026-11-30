# Erdős #142 white-paper pack

Version 0.3.2 · 2026-12-01 · 440 findings and 108 bounds.

The prose combines the current atlas and 20 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/main/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 157,097 | `281487c41cf392af` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 319,090 | `fd1626f03e2a1706` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 512,962 | `0c1eb04ddea1abfd` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 241,119 | `175cb4b7bae0f2b3` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,826,593 | `aa305331e2b22871` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 236,074 | `7aff936c7958b5c0` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 738,457 | `51f6999a21a18db9` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 508,175 | `e8293f4ed2a1df74` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 481,238 | `d666d6127bab6f69` |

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
