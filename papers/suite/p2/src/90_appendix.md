# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `26b0d9c9ea289b523b9a45eb59c049e4508c2c12`. The release tag also contains the rendered papers and finalized manifests.

**Registers and generators.**

- `FINDINGS.tsv`  
  `278c0c3ece4941306b85e685f893fa1b18bf13fb3b3c88a42775e91aaffc6d64`
- `BOUND_ZOO.csv`  
  `b8f9e9a78e45a093d3d78ee95349aef360d3c53ea0638a633d353d54086d00a5`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `11f9f62b83608cb7d60f93b1af6794a56d699dae1c54b2c60238710e3b4a6f73`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `97834b654d5ef18306da8b5dfcc6bb176dad797651f39fb7c5b8bda4f2ba1e67`

**Manifests.**

- `MANIFEST.sha256`  
  `0a5be15110b41c692fd7a645e1716704c8d02b5156b00b25e7638cc366c6cfde`
- `RELEASE_MANIFEST.sha256`  
  `7705d2ba1a2f8fbc4b422f9fe522e8b59eaa5e86bf230f12a77938896252b6d6`
- `data/MANIFEST.sha256`  
  `818bb7b19d48574fe423079a5095f292c421b989b0b858cbcca7bd1103661fd4`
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

**Build environment.** pandoc 3.14, xelatex unavailable, dot - graphviz version 16.1.2 (20261121.0218), Python 3.12.10. Rebuild with `python papers/suite/build.py`.
