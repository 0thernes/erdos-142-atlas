# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `7ed93181946f21aa88601b96d0a8c798f8e920e9`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `ee99e6109136f254ddda537e92c7ad45f7ac8cc0b8ae84200f382f58b3498708`
- `BOUND_ZOO.csv`  
  `4cb42c1db9cb287d5c31d95d9d90b23e85c70d4e9029deadda8c6a6635a418f4`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `794b159e6f3b6930b1b8e66d325e77e5324cbecf33cad22262f25bdff669718c`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `e45dd2d887764754f5d32fdb41d8c9c8c27c0d3172666e06d01bb52bc35d1503`

**Manifests.**

- `MANIFEST.sha256`  
  `61b786ff7efe8a6f2309fbdf81c2bed737e9de9bbb162bb7ba7a1b9e672e27fc`
- `RELEASE_MANIFEST.sha256`  
  `c8660eaf0661d9089182ffc954e57365beb854168e4c9e6844b75dc99c56718e`
- `data/MANIFEST.sha256`  
  `66e143392c05af7232ee8b5956b36e41ace46ee22f4f2e21dfd36fddc1922e19`
- `grok-dossier/MANIFEST.sha256`  
  `79d7094caba9252f6c49edd071c2c6b3f8dfa23bc5bc0df2ca470f7f42c55728`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`
- `grok-dossier/beta_ladder/verify.py`  
  `d5029d8aadbbce730227986974c1f347a62315a3d01c79bc15dfe96f7053baff`
- `grok-dossier/beta_ladder/verify_k.py`  
  `1b53e1427adad96a05bfa172b7028172bc4ba93ec8c3e7ca2c21cf61f0aa9397`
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
  `d639dedd3db255869b7423db0ace80b4f4514a8fc7708efba1b0e9e8bf9735a1`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
