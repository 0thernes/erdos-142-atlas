# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `365655f7ea07aad41bd568885b050174826da267`. The source commit identifies the input artifacts for this rendering.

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
  `5d5b23a9b0593e0f8c90982d7c4e8548734fb6f915975dc8511fe17681abca40`
- `RELEASE_MANIFEST.sha256`  
  `ac8d201952793b219d626c0c953e6d4cc26816bd790bcc534f312e7846e43d7b`
- `data/MANIFEST.sha256`  
  `48f6d0955b690520f5a3c1e8d2e19442f2c3eb9a5791ed313424b77d99d78160`
- `grok-dossier/MANIFEST.sha256`  
  `4d0453bb8b2e44ecdb5110921dedb5419490991e49795ec6318ba12e87df172a`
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

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0+20260731`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
