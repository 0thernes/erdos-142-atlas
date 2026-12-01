# Erdős #142 Atlas paper series

Five papers built from one state of this repository. Each is published as Markdown (readable on GitHub) and as PDF. Cross-references have the form [P2, §3]. Every number in the papers is read from a tracked file at build time (`generated/facts.json`, `generated/t_*.md`), or is stated in a source file under `p*/src/` with its repository source.

Read the [frontier addendum](FRONTIER-ADDENDUM.md) alongside P1 for the expanded density tables, the exact walk comparison, and the contributor and priority record. The [v0.4.0 scientific and checksum corrections](ERRATA-v0.4.0.md) identify the completed 26-site certificate, the general boundary proof, the modulus-five interval and the source commit for all 61 appendix digests.

| | paper | Markdown | PDF |
|---|---|---|---|
| P1 | Main White Paper (edition 3.0 of the Grok-seat paper): problem, frontier, results with evidence labels, novelty, errata, open questions | [md](E142-P1-Main-White-Paper.md) | [pdf](E142-P1-Main-White-Paper.pdf) |
| P2 | Methods, Verification and Audit Dossier: how claims were produced, tested, certified, and how to falsify or reproduce them | [md](E142-P2-Methods-Verification-Audit.md) | [pdf](E142-P2-Methods-Verification-Audit.pdf) |
| P3 | Navigator: executive summary, reading guide, contents of all five papers, repository map, glossary, notation, subject index, conclusions | [md](E142-P3-Navigator.md) | [pdf](E142-P3-Navigator.pdf) |
| P4 | Atlas: taxonomy, entity-relationship model, dependency and cross-reference graphs, charts generated from the registers | [md](E142-P4-Atlas.md) | [pdf](E142-P4-Atlas.pdf) |
| P5 | Open Problems, Errata and Risk Register: research agenda, register state, errata, decided conflicts, risks, owner-only actions | [md](E142-P5-Open-Problems-Risk-Register.md) | [pdf](E142-P5-Open-Problems-Risk-Register.pdf) |

**Status.** Erdős #142 is open; the series does not solve it. The papers are AI-drafted (Grok seat) for the maintainer, and **not peer-reviewed**. "Certified" means a machine-checked certificate, never human review.

## Build

```
pip install -r papers/suite/requirements.txt   # plus pandoc 3.1, XeLaTeX with TeX Gyre Pagella, graphviz (dot), poppler (pdfinfo)
python papers/suite/build.py                   # all five; or: python papers/suite/build.py p1 p4
```

`build.py` runs, in order: `tools/suite_data.py` (facts, generated tables and the ten figures, from `FINDINGS.tsv`, `BOUND_ZOO.csv`, `ZONES.csv`, `PORTALS.csv`, the conflict files, the Grok register inputs, `lab/out/dedupe.json`, `git ls-files` and `git log`); `tools/appendix.py` (artifact digests); `tools/navigator.py` (P3's contents and index); then pandoc and XeLaTeX for each paper. P3 is built last because it quotes the page counts of the others (`generated/pages.json`).

| path | what |
|---|---|
| `p1/src` … `p5/src` | sources, one Markdown file per section |
| `common/refs.bib`, `tools/refs_verified.json` | bibliography; resolution record against Crossref and arXiv |
| `common/widths.lua` | pandoc filter for table widths and breakable code spans |
| `data/theorem_deps.tsv`, `data/lc_table.json` | the theorem dependency edges (from P1's proofs) and the log-concavity table |
| `generated/`, `figures/` | build outputs (committed, so the Markdown renders on GitHub) |

Earlier editions of the main paper are kept in `grok-dossier/` (`WHITE_PAPER_edition1.*`, `_edition2.0.*`, `_edition2.1.*`). Licence: Apache-2.0 (see `../../LICENSE`, `../../NOTICE`); OEIS data quoted in the papers are CC BY-SA 4.0.
