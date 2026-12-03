# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `3e298c65c50f5a1d6c226a3a536ef3e9f8bdbcd1`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `2cc5205b75ca9437c8c454fac69d77268fa469be0461347207662d45b024252d`
- `BOUND_ZOO.csv`  
  `90ccc50d6c705a588f956dcdb5389833b0434e932bf86107d66ca1b2b71d8706`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `fb198748f936cb76a5abba9692b533b1c9a9c84f05d46bca339574b475aec46b`
- `lab/out/dedupe.json`  
  `a9d58f541a5490bdf228a926c154a9faa34c0bbf3aa0844c153f5cfb2ebe1d93`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `14de5e3657e104b48ee2a24042567ba0c51f292b65eededd9e32b95c5f3707f1`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `dc7d7554e02516f9d63ae501d58204c889dfaeb583abf94357239f855af17d45`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
