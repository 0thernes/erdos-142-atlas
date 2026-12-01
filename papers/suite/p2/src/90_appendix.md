# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `36456490a5020db99b970fc6af8ad2c83a58af84`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `f5e2a6649d100f341d62ca245852dd1b8acb719ec0031413398cc950a4384639`
- `BOUND_ZOO.csv`  
  `d6d246e1a105b8e34eef6a6de568995c1dd89c7a101925d2351141528384e8b6`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `cb0f2654d34fb2e5a5aa1269ae2d122bae61f8be50eb9a45c3f44e4d3fd3768c`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `8fcf4de3e25c857bddf9194f101004fee04632fd89af7d5689db988968b9a383`

**Manifests.**

- `MANIFEST.sha256`  
  `6259ad023e3966cc282fcefe553b2fd92568fd84c2bad2deb0046c86d9cd76d0`
- `RELEASE_MANIFEST.sha256`  
  `6176bf36c94a10bfeeed2b76c2fb451d3dfb82a5448ff17c0abf7d519a5ca232`
- `data/MANIFEST.sha256`  
  `080ce21312aabefcfc42798b847ddfd0468126dc4652e1bae5a7c81e9aebcd56`
- `grok-dossier/MANIFEST.sha256`  
  `6bf1a9f0c08aa8b85f5f8a111141002f9401e9aadae7d0d96325d3e2705b1d73`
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
  `e52bab8a22861b352bb74dfad5ce5a7b13ca6216c0ca3b35f6c796c479f67915`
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
  `3fa1ec65ee1a73773d5d51ffb3bf14c03b017c9fbdb493487b5b8c10febc24b3`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
