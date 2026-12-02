# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `2854e750f59fabc6f5d100325f43374464575728`. The source commit identifies the input artifacts for this rendering.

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
  `9228492f85081100acb402ddd2e82586746017ee194f2e8c011dd91d0628576f`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `98dd05818312bd6e3c418b7068d60fe7e84e33c2c9c6577ffca95fb67e190159`
- `papers/suite/tools/suite_data.py`  
  `154054e17c18f234dbb0f9ee3e2c93dc7adbfa3b420e5df518389ac40c08efad`

**Build environment.** `pandoc 3.9`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
