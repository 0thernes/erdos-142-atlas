# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `7758e20a73540f5f42881b3e811824ff72dabb86`. The source commit identifies the input artifacts for this rendering.

**Register inputs.**

- `grok-dossier/open_issues_sweep.tsv`  
  `79e435bfb1ddea049b68bcd0c16e56f8ca64f83659fe37cfc9b40bcb3aed2956`
- `grok-dossier/errata_status.tsv`  
  `bca2d0a84184081fb8f67cced6201a6ae5f4cab026ef581ef88d6f9b3b0fc9b8`
- `grok-dossier/alex_only.tsv`  
  `e36af10beed9e69c1b027dc01ba9b58d3f3c6c103ef9abadce2d521d6132eaf7`
- `grok-dossier/resolutions.tsv`  
  `17f8ee1442202d1af46451d462ab178383e82d9c8303e6b2b22cf3f9e021cc32`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `FINDINGS.tsv`  
  `bb27ef20262b71d2a3dbe639a74bc894b1723760b5413b0fb61bd7a73a5290e0`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `98dd05818312bd6e3c418b7068d60fe7e84e33c2c9c6577ffca95fb67e190159`
- `papers/suite/tools/suite_data.py`  
  `4086be5c13a411a4d569fa2de0c7827afb4e288aaaf9c39723b5f62ede34d68a`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
