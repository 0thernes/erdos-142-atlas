# Build files for the Grok-seat white paper, edition 2.0

`src/` holds the Markdown sources (one file per section) and `refs.bib`. `bash build.sh` rebuilds `../WHITE_PAPER.md` (GitHub Markdown) and `../WHITE_PAPER.pdf` with pandoc 3.1 and XeLaTeX (TeX Gyre Pagella). `widths.lua` sets table column widths and lets inline code break in tables. `header.tex` holds the running head.

`refs.py` resolves every arXiv identifier (abstract page meta tags) and every DOI (Crossref REST API). Its output is `refs_verified.json` (fetched 30 Nov 2026). `lc_table.json` is the top-coefficient table behind Table 6, with OEIS A334187 provenance for rows up to 70.

Edition 1 (29 Nov 2026) is kept unchanged as `../WHITE_PAPER_edition1.md` / `.pdf`.
