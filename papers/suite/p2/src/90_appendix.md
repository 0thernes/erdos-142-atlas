# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `6708b0717b81b3a9706b99b165f6bdb8019bb3b4`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `7213402c960719f4510d40b5e07c1cac90f1e23614bb4a96a30e7cd131ea5d80`
- `BOUND_ZOO.csv`  
  `fbd3aa96f10e694e9d243b47f39d31d3aa0abe1cda0a4dea17df06288bc79506`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `ef8d7e33069734b9b8fd502ca13eec6a56dda3ee4fbe784e922f0c2f76ac0f03`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `e6050748ef122a649326e64e6614a599f82f676461f7b8b183bafec050aa8ec4`

**Manifests.**

- `MANIFEST.sha256`  
  `cf68cf277ec3ffa545bc2ab9459b122ee30745695d3d6785b55912c9237cb63b`
- `RELEASE_MANIFEST.sha256`  
  `6534265867d5277035cae24cc22e062daeafee2e75ef8f4e66912b6d7ad31a63`
- `data/MANIFEST.sha256`  
  `ba6be2d4cfcb4e408fe5c0f481667013e173f80da159cb75d4129b139e78e663`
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
  `539aa0a0ad85734837e583dd8e10d0f6f680a7a42fa24bdf02d1319927258c7b`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
