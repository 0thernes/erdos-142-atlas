# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `846546284fcdc76b31ba348fd9f28cdca9c19923`. The source commit identifies the input artifacts for this rendering.

**Register inputs.**

- `grok-dossier/open_issues_sweep.tsv`  
  `d15720b82848461f94680ce3119e413bb28d6614f5a62707bf3ca848ff6b5934`
- `grok-dossier/errata_status.tsv`  
  `21c11b73c8dc42fc5d65eaa4bc25e41fbf239e67b4c1d48be7bc2a6c1b2cda8d`
- `grok-dossier/alex_only.tsv`  
  `d3bb6922bf46b49cc79ab7412eced0a3e07a2f4ce0ffc62961e004cef8458841`
- `grok-dossier/resolutions.tsv`  
  `17f8ee1442202d1af46451d462ab178383e82d9c8303e6b2b22cf3f9e021cc32`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `FINDINGS.tsv`  
  `f15b3d3e75fd277aad428168393e3f2b1f6afb593e735650f43bd517dd2ed8d6`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `98dd05818312bd6e3c418b7068d60fe7e84e33c2c9c6577ffca95fb67e190159`
- `papers/suite/tools/suite_data.py`  
  `f290d37e01eb38933b5038a84d8f30a6dad66acc9edc3eef35fa57ef82ca8ad5`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
