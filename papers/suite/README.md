# Erdős #142 Atlas paper series

**Correction to Papers I and III.** The archived edition adds 117 exact pairs to the printed table. The later addendum reaches 118 at the six-term cutoff $D=11$. See the [corrected page references, period-eight counterexample and replay](../../docs/research/paper-corrections/README.md) before using the historical totals or changing the convention on repeated residues.

**Domain of the logarithmic defect.** For $k\ge 2$ and $N\ge 1$, the defect is positive exactly when $N\ge k$. The [finite threshold note and Lean proof](../../docs/research/variant-bounds/README.md) correct a hypothesis in the historical variants draft.

Five papers built from one state of this repository. Each is published as Markdown (readable on GitHub) and as PDF. Cross-references have the form [P2, §3]. Every number in the papers is read from a tracked file at build time (`generated/facts.json`, `generated/t_*.md`), or is stated in a source file under `p*/src/` with its repository source.

Each volume prints its full research-input revision. The generated facts and page-count table belong to that edition. The appendix verifier checks the four digest lists against the corresponding Git blobs and the printed PDF entries. [Edition facts](generated/facts.json) · [PDF page counts](generated/pages.json) · [Original v0.4.0 volumes](https://github.com/0thernes/erdos-142-atlas/tree/v0.4.0/papers/suite)

On December 1, 2026, a fresh SAT proof replay regenerated and checked all 312 finite interval cases and all 26 cyclic cases. [Interval receipts](../../grok-dossier/lab/verified_sat/replay-2026-12-01/README.md) · [Cyclic receipts](../../grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md)

Read the [frontier addendum](FRONTIER-ADDENDUM.md) alongside P1 for the expanded density tables, the exact walk comparison, and the contributor and priority record. The [v0.4.0 scientific and checksum corrections](ERRATA-v0.4.0.md) identify the completed 26-site certificate, the general boundary proof, the modulus-five interval and the source commit for all 61 appendix digests.

| | paper | Markdown | PDF |
|---|---|---|---|
| P1 | Main White Paper (Edition 12.0, atlas v0.24.0): problem, frontier, results with evidence labels, novelty, errata, open questions | [md](E142-P1-Main-White-Paper.md) | [pdf](E142-P1-Main-White-Paper.pdf) |
| P2 | Methods, Verification and Audit Dossier: how claims were produced, tested, certified, and how to falsify or reproduce them | [md](E142-P2-Methods-Verification-Audit.md) | [pdf](E142-P2-Methods-Verification-Audit.pdf) |
| P3 | Navigator: executive summary, reading guide, contents of all five papers, repository map, glossary, notation, subject index, conclusions | [md](E142-P3-Navigator.md) | [pdf](E142-P3-Navigator.pdf) |
| P4 | Atlas: taxonomy, entity-relationship model, dependency and cross-reference graphs, charts generated from the registers | [md](E142-P4-Atlas.md) | [pdf](E142-P4-Atlas.pdf) |
| P5 | Open Problems, Errata and Risk Register: research agenda, register state, errata, decided conflicts, risks, owner-only actions | [md](E142-P5-Open-Problems-Risk-Register.md) | [pdf](E142-P5-Open-Problems-Risk-Register.pdf) |

**Status.** Erdős #142 is open; the series does not solve it. The papers are AI-drafted (Grok seat) for the maintainer, and **not peer-reviewed**. "Certified" means a machine-checked certificate, never human review.

## Build

Install the Python requirements, Pandoc 3.2 or later and either Tectonic or the XeLaTeX and BibTeX executables. Both engines render the same `amsart` document using TeX Gyre Pagella, TeX Gyre Pagella Math and DejaVu Sans Mono. Tectonic runs BibTeX internally. Graphviz renders figures when their graph descriptions change. On Windows, the figure generator gives Graphviz a temporary Fontconfig configuration that exposes the bundled DejaVu fonts and Windows font directories and disables optional ligatures. It includes any supplied Fontconfig settings and honors an explicit Pango-Cairo backend. On Linux and other hosts with `/etc/fonts/fonts.conf`, it points Graphviz at `common/fonts.conf`, which includes the system configuration and also disables those ligatures. Pandoc 3.1 wraps each section in `\hypertarget`, which breaks the bibliography placement; Pandoc 3.6.4 is known to work.

```
pip install -r papers/suite/requirements.txt   # plus Pandoc, Graphviz dot and XeLaTeX or Tectonic
python papers/suite/build.py                   # verify and publish all five volumes
python papers/suite/build.py p1 p4             # render private previews under .tmp/
python papers/suite/tools/verify_appendices.py --pdf
python papers/suite/tools/verify_glyphs.py
```

The glyph check also uses PDFium to verify the coordinates of each extracted text rectangle against the page's crop and media boxes, with one PDF point of tolerance. In revision `14c59c1`, four embedded Graphviz diagrams in P4 produced twelve misplaced rectangles in extracted text. A controlled replay changed only the ligature replacement metadata in the embedded forms. All twelve rectangles returned to the page and the rendered pixel hashes for pages 7, 12, 13 and 14 stayed identical. The full build checks the geometry before publishing the volumes. [Affected P4 artifact](https://github.com/0thernes/erdos-142-atlas/blob/14c59c1dbaefb34b118fe7337bf5bdccb4a84044/papers/suite/E142-P4-Atlas.pdf)

The builder stages the shared tables, figures and four digest appendices before typesetting. It builds P3 last and repeats that volume if its own page count changes. A full release requires a positive page count for every PDF and a successful comparison of source commits, artifact paths and printed digests. Named-volume previews report their own directory. A failed render leaves the published volumes in place.

| path | what |
|---|---|
| `p1/src` … `p5/src` | sources, one Markdown file per section |
| `tex/` | the LaTeX and BibTeX outputs for the five printed volumes, with their shared bibliography |
| `common/refs.bib`, `tools/refs_verified.json` | bibliography; resolution record against Crossref and arXiv |
| `common/widths.lua` | Pandoc filter for table widths, breakable code spans and mathematical symbols in text |
| `data/theorem_deps.tsv`, `data/lc_table.json` | the theorem dependency edges (from P1's proofs) and the log-concavity table |
| `generated/`, `figures/` | build outputs (committed, so the Markdown renders on GitHub) |

Earlier editions of the main paper are kept in `grok-dossier/` (`WHITE_PAPER_edition1.*`, `_edition2.0.*`, `_edition2.1.*`). License: Apache-2.0 (see `../../LICENSE`, `../../NOTICE`); OEIS data quoted in the papers are CC BY-SA 4.0.
