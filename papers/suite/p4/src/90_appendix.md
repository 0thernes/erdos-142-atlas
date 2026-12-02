# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `ae12290b723ebd81cfcf7bad089233556026c4bd`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `284b4fbcab603aa1109b3ee5eb6843048a7eb188e0abe1268cc74e71ff9f9e23`
- `BOUND_ZOO.csv`  
  `f3d7015054018f50823ef8b022ab527ee73ee10b7f3e885d554ed08c3f0baf9e`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `71f71220948d2f9565312d2a377229dc6a8163b64fd81f7bae609608571b097d`
- `lab/out/dedupe.json`  
  `2a5d0b48a29e3c3d5feb59ba78e115935a3442be89bcc00164b56cc6c03ade32`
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
