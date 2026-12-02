# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `6708b0717b81b3a9706b99b165f6bdb8019bb3b4`. The source commit identifies the input artifacts for this rendering.

**Register inputs.**

- `grok-dossier/open_issues_sweep.tsv`  
  `79e435bfb1ddea049b68bcd0c16e56f8ca64f83659fe37cfc9b40bcb3aed2956`
- `grok-dossier/errata_status.tsv`  
  `5b78b20c61e3f552211a328ed923fa0bbebf2b30657f705eb2f55d1ca5c82b8d`
- `grok-dossier/alex_only.tsv`  
  `e36af10beed9e69c1b027dc01ba9b58d3f3c6c103ef9abadce2d521d6132eaf7`
- `grok-dossier/resolutions.tsv`  
  `17f8ee1442202d1af46451d462ab178383e82d9c8303e6b2b22cf3f9e021cc32`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `FINDINGS.tsv`  
  `7213402c960719f4510d40b5e07c1cac90f1e23614bb4a96a30e7cd131ea5d80`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `98dd05818312bd6e3c418b7068d60fe7e84e33c2c9c6577ffca95fb67e190159`
- `papers/suite/tools/suite_data.py`  
  `c215552bfdcd69dff0e86755378fb0603a46ac35f43db7639e2280501ef46dd9`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
