# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `6e6d24b36ab109ed81ffdf00fcc7671cfa4cb1f3`. The release tag also contains the rendered papers and finalized manifests.

**Registers and generators.**

- `FINDINGS.tsv`  
  `a9d4de2f7ac21eafadcd4f1b6a8053645619968839f05d18f844c5835b8c9967`
- `BOUND_ZOO.csv`  
  `85cadf854e530a086b5cd4bb18642e20b8a1d3010a98be59e2d301df22df0b5b`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `ea4c8364a21bb602ac57896ea014547a2ea8e8991767d92e3cdfb42c4cb227c6`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `d842b6dd34ac7a67db7084719b0acde60cdce4caa50faa0b89cfb2dec5dc849b`

**Manifests.**

- `MANIFEST.sha256`  
  `f3aafc11b5a7bda9869e83431b2a6bfec0d2641ae428217548622364df16e8c6`
- `RELEASE_MANIFEST.sha256`  
  `2b2c6965c2019a334dfc49f4fed2adc935499c45e05058b0c8b088d748c8f732`
- `data/MANIFEST.sha256`  
  `52a986ee154618d057b0d78b83b2445860a26d7ec972dc5f845aef23aae96eca`
- `grok-dossier/MANIFEST.sha256`  
  `3cceb0b161d8cc7682f300e36c9ddd258fcaad7c77daec8eb9cb59d42e8fd923`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`
- `grok-dossier/beta_ladder/verify.py`  
  `f0a73e2af0adbce579aaf27225568310179cd7c2259d6292da46ffd8ccd241a1`
- `grok-dossier/beta_ladder/verify_k.py`  
  `e6c75c0f44c79eba4ab0f1251708fae83093d02a5fc929e4fd03e2c80f950971`
- `scripts/lean_sorry_fence_audit.py`  
  `f1385edb9e5ba8a7bb742d7ecfd232fd3bd065cb12dfa95e98ae326e094b71bd`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `c766f1f8ae435ec21e6b1e59192bd9967df709ace03b7e9102dfca3c4c2eb4f3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `45791bc20d73c81484e529e982dfb82de201ba50135f5f650c059a904ed4f844`
- `.github/workflows/ci.yml`  
  `6e03de9f3a76f9c1a63cbb85be51ba391aeb65e6c2f89dcb37fec285a40d195b`

**Build environment.** pandoc unavailable, xelatex unavailable, dot unavailable, Python 3.12.10. Rebuild with `python papers/suite/build.py`.
