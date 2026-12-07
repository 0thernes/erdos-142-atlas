# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `2b88bd66bb02220850049f01e56df3960dabbfa2`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `226646223315adacb8c7b51dc8bc053f7540f5ae86a2cc55b840ebb9838326d4`
- `BOUND_ZOO.csv`  
  `aac0e2affc305205ba76edd7eccbfd5fcac27fd12655f1b331033c1d9df8596e`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `1c1ca828793fc403d608a6de6f8af13fd5e75cf7425e91b1e404a38dde64f0bc`
- `lab/out/dedupe.json`  
  `c1feba49cff20145029d847ec05dcd2fc8bde6cec66a848997d7d3785236ba12`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `14de5e3657e104b48ee2a24042567ba0c51f292b65eededd9e32b95c5f3707f1`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `3aabf6c12330ebc785f7b64630b4e71c77d7a1ae0b829efc50645f109a09337f`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
