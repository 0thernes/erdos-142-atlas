# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `0a9fde810e617c2afc3790e1eb54ebf788281f57`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `94f84df7b4667d28d8dfb25f26768cb887e2ab8f405b53a53eaabf3519b28d8e`
- `BOUND_ZOO.csv`  
  `82bf203f79f9474afb7e60706ea11884bc37812858efdcb8c858feaa22a82d93`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `3b19aa02178cc6eddfec3df0b7e6fb15a2a95312018f510da20385f90604c538`
- `lab/out/dedupe.json`  
  `0df63759c30ab659397e0e5bcf972c62bf58fa80fa376d7abc87f991a01fe333`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `24d9b420aa32ebc2b0872a2de8f36d1d3981c9d4ee7214ff6a476dd8cdefba86`

**Build environment.** pandoc 3.14, Tectonic 0.17.0, dot unavailable, Python 3.12.10. Rebuild with `python papers/suite/build.py`.
