# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `365655f7ea07aad41bd568885b050174826da267`. The source commit identifies the input artifacts for this rendering.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `d44f6cf212b63d0ad6e77d955b454dfd69eed9e87c34f4798dc463bfc20d0e61`
- `BOUND_ZOO.csv`  
  `59647c9895989466006198e2a0c96057d3fd5f6963920180caf8f5384ebe698f`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `866dbd170527962b67af33acec74f2bd9d78a005223f9c0be9c583ddb87dbec2`
- `lab/out/dedupe.json`  
  `e0d3cc6baa21ae05b3717f4ceb8480ef8da1885b07bc9ce1b35f58c65b863c79`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `58067a4a4de1c47d5ea637d64d2ddd367a9e59ef8650cfb9999f14d923d2c8bd`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
