# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `b2fec90530dba8ab29a8f163865d4022f2954475`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `35bf508c5c71e0def4a58975a5b1eb5c0b2a2f46059b417e0141a5667eddd957`
- `BOUND_ZOO.csv`  
  `969ce1827e7c96192b2f7772b5fab7347adfbb553ccd5abcbd2c7b000242c27b`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `59629a9b38b707599b58d7c4d17ebc809ce5edb56ebeb27605afd55f42fa3998`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `a44c18f3861be43165ab6eca736aaee76b30eb878c1780a7ed766a04b623301b`

**Manifests.**

- `MANIFEST.sha256`  
  `12f6ef6541c8e9a8020e7708909af311040db0cd7aacf7e335070d8274d91f92`
- `RELEASE_MANIFEST.sha256`  
  `f6bc5c7361f5c604e4b9324566fa3910d7c0da883f74a0c109f56c75becef4cd`
- `data/MANIFEST.sha256`  
  `379af28799490b3b742e565890590c60b5c8e86aa63f70de0da63d35bac75e2f`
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
  `ab6e650850bbed124738991633a07c3084cce21ac39f6b8888578d7d1a339235`
- `.github/workflows/ci.yml`  
  `78566d7cccb7050b9de07c81b1963a8ae4453cac35e7cd8b5296f357945e189a`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
