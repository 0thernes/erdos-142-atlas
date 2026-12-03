# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `b2fec90530dba8ab29a8f163865d4022f2954475`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `35bf508c5c71e0def4a58975a5b1eb5c0b2a2f46059b417e0141a5667eddd957`
- `BOUND_ZOO.csv`  
  `969ce1827e7c96192b2f7772b5fab7347adfbb553ccd5abcbd2c7b000242c27b`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `c358b4dd1814480cd06c6445d2085c58d28fdfae27549dec68c839ce83371d47`
- `lab/out/dedupe.json`  
  `a44c18f3861be43165ab6eca736aaee76b30eb878c1780a7ed766a04b623301b`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `14de5e3657e104b48ee2a24042567ba0c51f292b65eededd9e32b95c5f3707f1`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `ea0a3726654af950a09bc64580f0117ba1297e8d69ad6f99b2efa1ee18dcf39d`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
