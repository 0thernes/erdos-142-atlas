# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `6e6d24b36ab109ed81ffdf00fcc7671cfa4cb1f3`. The release tag also contains the rendered papers and finalized manifests.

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
  `de1aa726cbe11d487d1a76f34277c64107e0b110124677233d4756d82e892227`
- `FINDINGS.tsv`  
  `a9d4de2f7ac21eafadcd4f1b6a8053645619968839f05d18f844c5835b8c9967`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `4a35a39031a37e5a4928bcd19561176be1348ba70166ad869cb1f9b12d43cfd0`
- `papers/suite/tools/suite_data.py`  
  `aa9f2a94d2e371e3a9a99ef2218e92b9dab7167352e0e4c167b1120420f86df9`

**Build environment.** pandoc unavailable, xelatex unavailable, dot unavailable, Python 3.12.10. Rebuild with `python papers/suite/build.py`.
