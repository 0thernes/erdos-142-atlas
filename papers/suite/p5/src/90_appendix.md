# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `78048a14da19a747c6688298d12b278dc9b961bf`. The source commit identifies the input artifacts for this rendering.

**Register inputs.**

- `grok-dossier/open_issues_sweep.tsv`  
  `e4638f42ca8ea5e9a929dd6e2be5911268af2c231ebf592121f8fe881436f820`
- `grok-dossier/errata_status.tsv`  
  `978312aeb66549b0e2ad058293a4f4d0c56534d0a219fce9425468c54414cc51`
- `grok-dossier/alex_only.tsv`  
  `e36af10beed9e69c1b027dc01ba9b58d3f3c6c103ef9abadce2d521d6132eaf7`
- `grok-dossier/resolutions.tsv`  
  `1ab21ee90090dea1f31b8133e4b5b67b5e73af61d19c987b3a1385db238352e8`
- `seats/CONFLICTS.tsv`  
  `f866a4ba4041a1d164024f5aefd31082b80237b7fbad8b121988dd794d30aeb4`
- `FINDINGS.tsv`  
  `97f063b8d419ab4b79e7c17ab7060cfe406f9c5bd4a556a03c8b43ac2b7d77ee`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `4a35a39031a37e5a4928bcd19561176be1348ba70166ad869cb1f9b12d43cfd0`
- `papers/suite/tools/suite_data.py`  
  `70c030cde1695f1ca8d84a2f7ac9bad7ee60f0e3c4838504179ec05b0f133490`

**Build environment.** pandoc 3.14, Tectonic 0.17.0+20260731, dot - graphviz version 16.1.2 (20261121.0218), Python 3.12.10. Rebuild with `python papers/suite/build.py`.
