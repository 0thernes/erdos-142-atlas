# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `26b0d9c9ea289b523b9a45eb59c049e4508c2c12`. The release tag also contains the rendered papers and finalized manifests.

**Register sources of every chart and table.**

- `FINDINGS.tsv`  
  `278c0c3ece4941306b85e685f893fa1b18bf13fb3b3c88a42775e91aaffc6d64`
- `BOUND_ZOO.csv`  
  `b8f9e9a78e45a093d3d78ee95349aef360d3c53ea0638a633d353d54086d00a5`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `seats/CONFLICTS.tsv`  
  `de1aa726cbe11d487d1a76f34277c64107e0b110124677233d4756d82e892227`
- `seats/grok-google-ai-conflicts.tsv`  
  `244f50c971072d423370c9d4be94fa2215037bcfc98663bceb8cd732cccd4794`
- `lab/out/coverage.csv`  
  `d17a5688365ed5f9118784518316c2df17cd962f0a1e31e3d8e3f6efa5331a77`
- `lab/out/dedupe.json`  
  `97834b654d5ef18306da8b5dfcc6bb176dad797651f39fb7c5b8bda4f2ba1e67`
- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `papers/suite/data/theorem_deps.tsv`  
  `3f496911211016f02f9e00e9e65a68fd24fa0aa61187c68a65afae2253e22fb6`

**Generator.**

- `papers/suite/tools/suite_data.py`  
  `aa9f2a94d2e371e3a9a99ef2218e92b9dab7167352e0e4c167b1120420f86df9`

**Build environment.** pandoc 3.14, xelatex unavailable, dot - graphviz version 16.1.2 (20261121.0218), Python 3.12.10. Rebuild with `python papers/suite/build.py`.
