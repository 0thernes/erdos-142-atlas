# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `0a9fde810e617c2afc3790e1eb54ebf788281f57`. The source commit identifies the input artifacts for this rendering.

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
  `94f84df7b4667d28d8dfb25f26768cb887e2ab8f405b53a53eaabf3519b28d8e`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `4a35a39031a37e5a4928bcd19561176be1348ba70166ad869cb1f9b12d43cfd0`
- `papers/suite/tools/suite_data.py`  
  `24d9b420aa32ebc2b0872a2de8f36d1d3981c9d4ee7214ff6a476dd8cdefba86`

**Build environment.** pandoc 3.14, Tectonic 0.17.0, dot unavailable, Python 3.12.10. Rebuild with `python papers/suite/build.py`.
