# Current-status site generator (Grok seat)

Builds a static companion site from live repository data (bounds, Lean coverage, certificates, findings, evidenced contributors).

The official GitHub Pages site is already published by another lane at <https://0thernes.github.io/erdos-142-atlas/> (HTTP 200 verified). Its front page is the 30 November 2026 research dossier, generated from `reports/Erdős 142 Opus research dossier.md` by `site/build_site.py` and deployed by `.github/workflows/pages.yml`. Grok does not add a second `deploy-pages` workflow, which would overwrite that site, and does not edit `site/`, `reports/` or `pages.yml`. See handoff GR214.

This generator exists so a current-status preamble (exact $\beta_4(22)=16/39$, the $\beta_3$ ladder, Lean and SAT counts, evidenced attribution) can be previewed locally and, if the site owner agrees, published as a companion path.

## Build

From the repository root (Python 3 standard library only; pandoc optional, for the historical report):

    python3 -B grok-dossier/pages/build.py --out _site

Or `just pages`. Open `_site/index.html`. Do not commit `_site/`.
