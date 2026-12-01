# Erdős #142 white-paper pack

Version 0.4.0 · 2026-12-01 · 500 findings and 117 bounds.

The prose combines the current atlas and 20 source appendices. Historical records are retained verbatim in the data exports. At cutoff 27, the earlier upper bounds 517/1746, 16/55 and 25/86 remain valid. The exact scalar-relaxation optimum is 25/86. A later exact proof gives 2/7 at 27 and 3/13 throughout 39–51. [Latest proof](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_prefix_crosscheck/cutoff39.md) [Scalar and conditioned certificates](https://github.com/0thernes/erdos-142-atlas/blob/main/lab/astra_multilag/README.md)

Earlier packs on 30 November 2026 included the initial export (cffba7a), the 280-finding/78-bound update (5c125d3) and the atlas section renumbering (49d6116). The row counts above refer to this build. [Findings source](https://github.com/0thernes/erdos-142-atlas/blob/main/FINDINGS.tsv) · [Bounds source](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv)

| File | Bytes | SHA-256 (first 16) |
|---|---:|---|
| [ERDOS_142_ATLAS.csv](ERDOS_142_ATLAS.csv) | 194,235 | `473f2241ba0203da` |
| [ERDOS_142_ATLAS.html](ERDOS_142_ATLAS.html) | 345,531 | `228e020bda6c326d` |
| [ERDOS_142_ATLAS.json](ERDOS_142_ATLAS.json) | 584,022 | `0b32c7085ca19889` |
| [ERDOS_142_ATLAS.md](ERDOS_142_ATLAS.md) | 261,739 | `1ca06eff4144be27` |
| [ERDOS_142_ATLAS.pdf](ERDOS_142_ATLAS.pdf) | 2,945,978 | `b0c216a52b6dbb5b` |
| [ERDOS_142_ATLAS.txt](ERDOS_142_ATLAS.txt) | 256,652 | `eb97e1d8b76bd6dd` |
| [ERDOS_142_ATLAS.xlsx](ERDOS_142_ATLAS.xlsx) | 836,884 | `909579722c469ee3` |
| [ERDOS_142_ATLAS.xml](ERDOS_142_ATLAS.xml) | 578,760 | `5cfd4b8939fbeed4` |
| [ERDOS_142_ATLAS.xsd](ERDOS_142_ATLAS.xsd) | 2,628 | `860514ba65ca0e55` |
| [ERDOS_142_ATLAS.yaml](ERDOS_142_ATLAS.yaml) | 548,264 | `9fba6cb965674439` |

Markdown, HTML, PDF and plain text contain the paper. HTML and PDF retain mathematical signs and clickable citations. Source links resolve to GitHub when the pack is opened from disk.

JSON, YAML and XML contain the meta record, section text, and every column of both registers. The XSD validates the XML structure. CSV mirrors the findings register. The workbook contains both full registers, metadata, a section index and chunked section text.

Install dependencies with `python -m pip install -r requirements.txt` and set `CHROME_BIN` to the Chromium, Chrome or Edge executable if necessary. Run `python scripts/build_white_paper.py` from the repository root to render all ten formats, assemble the ZIP and verify the edition before publication. Add `--refresh-links` to recheck external URLs. The link-status file records each observation date.

## Pack extras

| File | Role |
|---|---|
| `CHANGELOG.md` | version history of the pack |
| `HARDENING_LOG.md` | build, checks, known limits, AI disclosure |
| `LINK_STATUS.tsv` | HTTP observations for the listed sources, dated by row |
| `README.md` | reader's guide and reproduction instructions |
| `LICENSE` and `NOTICE` | repository licence, attribution, and third-party terms |
| `ERDOS_142_ATLAS.zip` | the whole pack as one archive |
| `MANIFEST.sha256` | SHA-256 of every pack file except itself |

**Appendices I–T** cover the original idea register, Tsotchke fit and execution, the density ladder, relaxation models, interval and complement results, contributor provenance, and independent proofs and finite checks.
