# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `19b251ba955560c2474137db12ee5db503b33e38`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `d46ec21d8f7fe1183f777abae4161d97d3f5c54cb39877d7219d1326359a1bc5`
- `BOUND_ZOO.csv`  
  `03e8da280f656a64268179a17c0683b224fc18ea207af9b8c8278306f3e0b2a1`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `064bc0ec82ae62fb7ed47ebf3244aa2e5b8f50d5e551dac84ca229fb884e3be0`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `afaa0749c67bb8641a59db6e5338ba95c65f077546308ec08fd39e07388d2ffe`

**Manifests.**

- `MANIFEST.sha256`  
  `f66e79e2d9b2955172b8f373c7928159655cc9efcc4d1a5928b2688ce9203125`
- `RELEASE_MANIFEST.sha256`  
  `738c06f9be3b83cd8a61ca8095c18064648300e9a2c6f8807dc4b6b93218162b`
- `data/MANIFEST.sha256`  
  `5d81f7952bbd25b94be052d758bb5ec13e3ac160261a6b89ccfd671ca7158a8f`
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
  `3a5e4ca82e99caffb46c532f080dd962aab062d234f6398e88526fbf805e277c`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
