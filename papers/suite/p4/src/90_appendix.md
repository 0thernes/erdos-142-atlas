# Appendix A. Artifact digests {.unnumbered}

Each artifact behind this paper, with its SHA-256 digest at the build of release v0.4.0. Check with `sha256sum <path>` from the repository root at tag `v0.4.0`; `MANIFEST.sha256` lists every tracked file.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `3a01a219246542da6a72867387dc1d2860b933fb12d26237621474e8b3b6413e`
- `BOUND_ZOO.csv`  
  `efd79007227fad8b41dffc7742a2ad472a89da4fc8ff3dc998bc537a64a8ff74`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `de1aa726cbe11d487d1a76f34277c64107e0b110124677233d4756d82e892227`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `2501fef7ceab66a87b5b95ddcb1f0173a3fc3c35447766fb083697e3f3f593cd`
- `lab/out/dedupe.json`  
  `7d658e1651663a91017caa1d996baf30ddcbc37948b3ee9ee6eeb9a0a4ffc4bd`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `82542dd94cd478085291a924c65a2b260652f28dffb250dc0b54497c32aeda2d`

**Build environment.** pandoc 3.1.11.1; XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian); unavailable; Python 3.13.5. Build: `python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and graphviz).
