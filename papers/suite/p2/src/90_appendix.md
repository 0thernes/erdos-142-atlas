# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `bb7a5db4ff6cfb9e9da4fa2ee0da7344fa814ec4`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `14c01f1b33dc5776b363c953ad06899ab804309117a85dca31998a0566d3fe40`
- `BOUND_ZOO.csv`  
  `59647c9895989466006198e2a0c96057d3fd5f6963920180caf8f5384ebe698f`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `855a148f3dcb9e9d31399c95eca62519fdeade46d2e8608ed7b1cf2a641292d5`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `009260d3902c5d9c2deaf83a8a0e104d11ebaa6ae07b6ba8671831b7a34d956a`

**Manifests.**

- `MANIFEST.sha256`  
  `f91072c432e05bcabb4f26c9abccda398a64b8c85d0cd34847d2c4b375ba453f`
- `RELEASE_MANIFEST.sha256`  
  `daacb2be91d5377b4054ad13a551cb0bc422a1cdee3a426c4384fafc489f521e`
- `data/MANIFEST.sha256`  
  `a82a1cb7cc0cab848629b83f5e7c9fa2799b478886a258b9cbb0bd87dea9e14a`
- `grok-dossier/MANIFEST.sha256`  
  `38d130f2c2dd445b2115cc8a580b32b05b7cd39ce5423318f0b0a3c980595467`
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
  `ce99271ee2707920e91cd502bda99eabd77f1857d9fc4403feb2433ec5b41b56`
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
  `b7c64d8d31135fecc3a54c4c6665e4ed68297959f6aa22e5be5c1e054eb3d934`

**Build environment.** `pandoc 3.1.11.1`, `XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`, `BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`, `Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
