# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `ea455658506864c20b6a42c383c1130590ae2d8b`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `d46ec21d8f7fe1183f777abae4161d97d3f5c54cb39877d7219d1326359a1bc5`
- `BOUND_ZOO.csv`  
  `03e8da280f656a64268179a17c0683b224fc18ea207af9b8c8278306f3e0b2a1`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `79703b0f7fae37c5635befb971ff42426256b3f40dbe1008d051e27742179d68`
- `lab/out/dedupe.json`  
  `afaa0749c67bb8641a59db6e5338ba95c65f077546308ec08fd39e07388d2ffe`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `4a465df88ce98a796673b9a2056457e4862593315ee8d77e610832c8817b31b5`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
