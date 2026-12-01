# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `6e6d24b36ab109ed81ffdf00fcc7671cfa4cb1f3`. The release tag also contains the rendered papers and finalized manifests.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `a9d4de2f7ac21eafadcd4f1b6a8053645619968839f05d18f844c5835b8c9967`
- `BOUND_ZOO.csv`  
  `85cadf854e530a086b5cd4bb18642e20b8a1d3010a98be59e2d301df22df0b5b`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `de1aa726cbe11d487d1a76f34277c64107e0b110124677233d4756d82e892227`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `12585391cfe4a7296168aa3daec521c7dbbd1d1e8d1b30266c50b9fbfd7742ff`
- `lab/out/dedupe.json`  
  `d842b6dd34ac7a67db7084719b0acde60cdce4caa50faa0b89cfb2dec5dc849b`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `aa9f2a94d2e371e3a9a99ef2218e92b9dab7167352e0e4c167b1120420f86df9`

**Build environment.** pandoc unavailable, xelatex unavailable, dot unavailable, Python 3.12.10. Rebuild with `python papers/suite/build.py`.
