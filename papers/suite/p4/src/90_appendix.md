# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `788a21f836e7db19bbf9d60a973ebc599c6d4196`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `40a3078e8c526682d94d1bd4fcba3d15388d377c466a9753f1a2d30544d95463`
- `BOUND_ZOO.csv`  
  `624ae0926aff1d6e036ffc56a7d44592d1be308a2fcee5b67f09b72e50d89cea`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `01ca12f5e7842a30b3407c61bf881ff1a115b0694c743e725b652f641b600efa`
- `lab/out/dedupe.json`  
  `d85bf75761e7ce6005f2b110ba7f77115cb3e5e634549a2141e639b984d22df5`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `e41b11d2dcc57a34101f9982990b4db47484ba57ddc62edacce5d1d0e94b84f0`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
