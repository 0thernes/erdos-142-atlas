# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `d5a9a9ed4e3ecfcddf6cdfeeba394327f1cdcefe`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `d44f6cf212b63d0ad6e77d955b454dfd69eed9e87c34f4798dc463bfc20d0e61`
- `BOUND_ZOO.csv`  
  `59647c9895989466006198e2a0c96057d3fd5f6963920180caf8f5384ebe698f`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `855a148f3dcb9e9d31399c95eca62519fdeade46d2e8608ed7b1cf2a641292d5`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `e0d3cc6baa21ae05b3717f4ceb8480ef8da1885b07bc9ce1b35f58c65b863c79`

**Manifests.**

- `MANIFEST.sha256`  
  `2171580db5fd29ec40523c3780c66ca79bf5c83e83ffe2fd79289c6e9fe47b13`
- `RELEASE_MANIFEST.sha256`  
  `cf03b20f659758b86481f8e1f5174dd7df68f73acaa88e12af0522b2406936bf`
- `data/MANIFEST.sha256`  
  `48f6d0955b690520f5a3c1e8d2e19442f2c3eb9a5791ed313424b77d99d78160`
- `grok-dossier/MANIFEST.sha256`  
  `90d6bbfab3ea8bc8ada747730b83f9dfd5516e5cb6730c24393884805a263565`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`
- `grok-dossier/beta_ladder/verify.py`  
  `f0a73e2af0adbce579aaf27225568310179cd7c2259d6292da46ffd8ccd241a1`
- `grok-dossier/beta_ladder/verify_k.py`  
  `e6c75c0f44c79eba4ab0f1251708fae83093d02a5fc929e4fd03e2c80f950971`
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
  `3fa1ec65ee1a73773d5d51ffb3bf14c03b017c9fbdb493487b5b8c10febc24b3`

**Build environment.** `pandoc 3.1.11.1`, `XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`, `BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`, `Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
