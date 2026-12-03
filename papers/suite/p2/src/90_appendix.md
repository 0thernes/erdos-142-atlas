# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `b495eaf1ec1a53b0431b2ca394c1951a2ec52ce7`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `4d81bd183a7534197789dfa2779035ffd73ae6aa5875a6ed54d2b6acc122b4fe`
- `BOUND_ZOO.csv`  
  `dddc01d0c4f7c8272cc9cdec3f5ce88ca9c17ab8c982ac40a59845a33d60ecd5`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `7488668cda34a7c9cb8fb40a70ceae013ef03979b1740894fe6557195a6064a6`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `beb60d515163a53cb86185dec8be2882dbf26022fa4d7902e659d140ff63d154`

**Manifests.**

- `MANIFEST.sha256`  
  `3d93e56ce9cc86a571cb5179884fc8a2b5afc68f13b8654113803cfa4e06632e`
- `RELEASE_MANIFEST.sha256`  
  `330b481aff53c24159d6c9f7e96d4571d3ef8c0df18d6c7f4a2b9d5b418747a4`
- `data/MANIFEST.sha256`  
  `8e573b57186b3060496e2ff0a57cb40ce408abe9e6e8fd31f6737bdd83af1aef`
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
  `778c0aa22f29a03b8018ad5f4587690683709bc688082bb1d1a1bfaef6c78d4c`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
