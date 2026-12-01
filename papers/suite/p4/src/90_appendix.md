# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `ca289208af4f85b414c0c386ab556556fed9ba51`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `e0ae4e6d0c628696336dc75005d68ad78a88dc101869dc8694f818a50235ff9b`
- `BOUND_ZOO.csv`  
  `e3505e4207b15b72bec0adc37c30165f058d06afe7ea2be623a74e19df1709d5`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `7080932671c27a447142588909a82e5080cb05a6447c28fa17ec11745a7d9599`
- `lab/out/dedupe.json`  
  `62e9a72849bde977467f1389f5441ebe535bfe3371730d8a4149edbd33c31b08`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `1af639828d53be5b2d3440e7c888bfd689a59c30b9378283e3a1fc935eb89e4f`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
