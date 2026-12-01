# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `60ef2ff8a0cc260415331967cc8428cf3bef3e88`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `a917388cf61b990ae7abd9731bd0aded5520a45ff1d7af6211a12c83cc3ae46b`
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
  `ec6d480e105efae01a6c7c4aeed422a7f96588c88ca4cf7e77b9470559771dee`
- `lab/out/dedupe.json`  
  `6493bec06bde826807b92abd87e365ee4767e50b99efc712aaa7afabf4e9be70`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `24d9b420aa32ebc2b0872a2de8f36d1d3981c9d4ee7214ff6a476dd8cdefba86`

**Build environment.** pandoc 3.14, Tectonic 0.17.0, dot - graphviz version 16.1.2 (20261121.0218), Python 3.12.10. Rebuild with `python papers/suite/build.py`.
