# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `f56289e42c99f51bbeba2341ed5a3af763717bba`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `932bb88234b0f607b525adb368728adf378b9054e45c16719f687f5e2ff076d0`
- `BOUND_ZOO.csv`  
  `260a9b0f3644d31b579ab10af7d5c04d7f6868ef87b7625400f8f19ef2810941`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `24604d29c510cc68a2e8a18319d499067131d59d23a68a7cee85bf8fac14d5ca`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `cff793bddd4915ecac759f1ba01a567ea42a79d588ebb06bb23e736ff56db3a6`

**Manifests.**

- `MANIFEST.sha256`  
  `900971cbee1ff9fdf9ffccea5643d4f32e374fdf8d93fdb86f6652201ce4e4d6`
- `RELEASE_MANIFEST.sha256`  
  `630b15aa0ec867560b502e60f1778f80deaccbbd70c7d55ff4c75286724358a5`
- `data/MANIFEST.sha256`  
  `64f6e85d37f57077b2b58a8551952201b51d7d22c8a872616f0e3a4776f16187`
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
  `eb2d3d8e5c54c078e81f9843e5dc60bc868da1c361f448c9478e6a7587b216fc`
- `.github/workflows/ci.yml`  
  `8e0e71108494a9c10c6bec810cc3cc274ae2a2104f602b6bdbf3cca8fa5ce81e`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
