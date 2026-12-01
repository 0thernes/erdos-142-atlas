# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `788a21f836e7db19bbf9d60a973ebc599c6d4196`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `40a3078e8c526682d94d1bd4fcba3d15388d377c466a9753f1a2d30544d95463`
- `BOUND_ZOO.csv`  
  `624ae0926aff1d6e036ffc56a7d44592d1be308a2fcee5b67f09b72e50d89cea`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `4e62ac23b05fd75fdde5e263ee7f61b73bd3dfa677bea411738f3f384279b0ba`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `d85bf75761e7ce6005f2b110ba7f77115cb3e5e634549a2141e639b984d22df5`

**Manifests.**

- `MANIFEST.sha256`  
  `007603bcd8aad4c0f3a947d27a865eb6888889c6eb3d9f1f669c0b42a7559894`
- `RELEASE_MANIFEST.sha256`  
  `983583c5fcfd7e8d54d4da1d3616a5ed575cab42a26eca178ff883cd7595c8b6`
- `data/MANIFEST.sha256`  
  `aaa4d2f060432c78fb5a3dd8bdf7b7c0f121a505f1676b1b025e7f84dce98a34`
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
  `f85864e898def63b02f077c7a5027271e3d720549155bd39bd562fe686660744`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
