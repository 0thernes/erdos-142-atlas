# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `a5b7dce3476e1a418d02f9b45ecc25e619b833d2`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `afacea0ae973b793154270bd486c5f1206e3131b9bc5c89c44e64add6ac7d390`
- `BOUND_ZOO.csv`  
  `59647c9895989466006198e2a0c96057d3fd5f6963920180caf8f5384ebe698f`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `cd73943b06c7c2525fc49087def59d8007ec6100d9af02a34a6fa3bcc90271d8`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `e69692baae7aa40a541a801251d5af579c9ad6a748ea970a2d2dcbc7ee0d6261`

**Manifests.**

- `MANIFEST.sha256`  
  `853062cb762d052bb8a7e3dbc8abfe1904bfe8c92230d3226d80a62c1184f3c7`
- `RELEASE_MANIFEST.sha256`  
  `5c9924def69ef88eed452671dfe87ecb0706770163fc1691185b8289200b4369`
- `data/MANIFEST.sha256`  
  `bd3394b4a05e6c8e00d45c24d41a71e89b17a99f93b50d28c48efa28b4c4b672`
- `grok-dossier/MANIFEST.sha256`  
  `79d7094caba9252f6c49edd071c2c6b3f8dfa23bc5bc0df2ca470f7f42c55728`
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

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
