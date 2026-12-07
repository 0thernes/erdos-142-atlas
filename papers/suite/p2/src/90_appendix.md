# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `572fb83d40403db37f5694a4e911e65e816588d7`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `7b2cf41f3b4461bcf92e41271b9e868f1ac88117358e082e741e58e5b0a0473e`
- `BOUND_ZOO.csv`  
  `9653901d77e92ae8bbb90b397273bca3368513db951b0c16a50e2ddf29def61e`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `6283e238f17b312498f90226750d884400fb36a1c3b9cbccb3f3626d35f5145f`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `d41a8ae9ef1e12cdf17efeaa454a7f4f923ad5e4591d5c54b1a018aee2ebea3c`

**Manifests.**

- `MANIFEST.sha256`  
  `3daf43b0fa9e93b744c3129733be4ac7b61a9c4699280e371d593bdd508f90fb`
- `RELEASE_MANIFEST.sha256`  
  `64c1a9279e16c43e10692e6c67efd0101214ab27e9185b2f9679219a81422382`
- `data/MANIFEST.sha256`  
  `0abe9d7dd0caac48c32954e9181bdea899eaa773c0bb90cada159117ced01bb8`
- `grok-dossier/MANIFEST.sha256`  
  `7552bbf67a9f03548090942c42441d7d67587a8d8c3de5e732d55e9072de9121`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `9c0614d94c410afaae5cd3f78fd1d8793ca8378ac0dca560d9e0ba4ff8b4b282`
- `grok-dossier/beta_ladder/verify.py`  
  `d5029d8aadbbce730227986974c1f347a62315a3d01c79bc15dfe96f7053baff`
- `grok-dossier/beta_ladder/verify_k.py`  
  `1b53e1427adad96a05bfa172b7028172bc4ba93ec8c3e7ca2c21cf61f0aa9397`
- `scripts/lean_sorry_fence_audit.py`  
  `23df72e985fa92d56752caf0fd99f027589b97b1efd2d97565b13b1ec4d6ddd1`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `2da7fd997c7fa4f7a28ddde40fc1a28ba886a41ddd9d99a7d55287adb77befe0`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `5608dfc5d90ebd2cd2480b005c80496149071ccd5585e6d9943342d1661585a3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `32c8816ed391574fa8f433235317a640093ea8ad2277578c53cd71b14e111225`
- `.github/workflows/ci.yml`  
  `cbe6160526f93681ab7f4ef781f6d81919e504f47a44048e3951b57e432dbcd7`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
