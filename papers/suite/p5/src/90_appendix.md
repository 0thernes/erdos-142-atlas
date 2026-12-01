# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `bb7a5db4ff6cfb9e9da4fa2ee0da7344fa814ec4`. The source commit identifies the input artifacts for this rendering.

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
  `14c01f1b33dc5776b363c953ad06899ab804309117a85dca31998a0566d3fe40`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `4a35a39031a37e5a4928bcd19561176be1348ba70166ad869cb1f9b12d43cfd0`
- `papers/suite/tools/suite_data.py`  
  `16fa97caf2dbe7639ec8ee7332b073580472ea9694013056205a48a73f87fa7f`

**Build environment.** `pandoc 3.1.11.1`, `XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`, `BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`, `Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
