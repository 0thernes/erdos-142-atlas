# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `3c5a54adf09f1de923b8facec2a14e510e15457c`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `2cc5205b75ca9437c8c454fac69d77268fa469be0461347207662d45b024252d`
- `BOUND_ZOO.csv`  
  `90ccc50d6c705a588f956dcdb5389833b0434e932bf86107d66ca1b2b71d8706`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `624b86a831b4bcdd53c5d2debc274682fca54da692400ae72a6cc0d871761da1`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `a9d58f541a5490bdf228a926c154a9faa34c0bbf3aa0844c153f5cfb2ebe1d93`

**Manifests.**

- `MANIFEST.sha256`  
  `b399c9d8235da306f1fdab1681c9661d7e9c53d60490ab11091060da5febea0e`
- `RELEASE_MANIFEST.sha256`  
  `eb448c72c014e35894e51b46aef0219dc506fb3a1dd8ed2c344a491edefe3153`
- `data/MANIFEST.sha256`  
  `83d2b2d68c4a14b90867daf9e2d8bc9d5da33e74bdaff34315cbbf68ade6001e`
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
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `5608dfc5d90ebd2cd2480b005c80496149071ccd5585e6d9943342d1661585a3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `ab6e650850bbed124738991633a07c3084cce21ac39f6b8888578d7d1a339235`
- `.github/workflows/ci.yml`  
  `78566d7cccb7050b9de07c81b1963a8ae4453cac35e7cd8b5296f357945e189a`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
