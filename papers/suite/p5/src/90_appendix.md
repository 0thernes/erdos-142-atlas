# Appendix A. Artifact digests {.unnumbered}

Each artifact behind this paper, with its SHA-256 digest at the build of release v0.3.7. Check with `sha256sum <path>` from the repository root at tag `v0.3.7`; `MANIFEST.sha256` lists every tracked file.

**Register inputs.**

- `grok-dossier/open_issues_sweep.tsv`  
  `e4638f42ca8ea5e9a929dd6e2be5911268af2c231ebf592121f8fe881436f820`
- `grok-dossier/errata_status.tsv`  
  `978312aeb66549b0e2ad058293a4f4d0c56534d0a219fce9425468c54414cc51`
- `grok-dossier/alex_only.tsv`  
  `e36af10beed9e69c1b027dc01ba9b58d3f3c6c103ef9abadce2d521d6132eaf7`
- `grok-dossier/resolutions.tsv`  
  `8940eb942d369744b6195f38ce848d9a15bbe97fa07d34d3776a932f14626ef7`
- `seats/CONFLICTS.tsv`  
  `de1aa726cbe11d487d1a76f34277c64107e0b110124677233d4756d82e892227`
- `FINDINGS.tsv`  
  `57957892bd67f3b42fdc356d73ba92129ccce825fe53867521d0dd562230fed3`

**Generators.**

- `grok-dossier/tools/make_open_issues.py`  
  `f9a61c1e79451f2842a1800caa38b5dd63858fc96b877eadb095565bd293e1a9`
- `papers/suite/tools/suite_data.py`  
  `f5ad9a5e2b46d4b9436923169939ebd853fc39e837e03fcec173d666e7f62502`

**Build environment.** pandoc 3.1.11.1; XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian); unavailable; Python 3.13.5. Build: `python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and graphviz).
