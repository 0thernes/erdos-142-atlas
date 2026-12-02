# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `a13487c3b21300372182b083b42bb9b11869e974`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `751f48d35ecb83455b7c3246358bceba360d684b2023629bd85054af69bd5d81`
- `BOUND_ZOO.csv`  
  `4c35b34e018ad03bb52668f0aea23469f61f59e09a7eec9db338ccf42fea726b`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `b5c2b6444256115ef340f4988237cd72e76a258a5d67c6f6d98fa67383c26fe8`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `cce10802765c154f95b01d89f2836d2a94c110b5212e07ff2950ee16d6f376e0`

**Manifests.**

- `MANIFEST.sha256`  
  `8c83cc104ee818357d7983c21613ffabf78584dbfdc30cc7a83187992d5056db`
- `RELEASE_MANIFEST.sha256`  
  `07d0a29e702ad5a3a8d52d93043f8d6388a19f9732ae0b9baa5f7882ac4165ae`
- `data/MANIFEST.sha256`  
  `2b45898f425754e1b7e996d7c4e0c4734483bb2d66e1006e69df156b84c939e8`
- `grok-dossier/MANIFEST.sha256`  
  `7552bbf67a9f03548090942c42441d7d67587a8d8c3de5e732d55e9072de9121`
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
  `23df72e985fa92d56752caf0fd99f027589b97b1efd2d97565b13b1ec4d6ddd1`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `5608dfc5d90ebd2cd2480b005c80496149071ccd5585e6d9943342d1661585a3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `45791bc20d73c81484e529e982dfb82de201ba50135f5f650c059a904ed4f844`
- `.github/workflows/ci.yml`  
  `1617d7d2cb0828544b16620f78ea78069a941457cf3a02d06af28e5332fa288e`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
