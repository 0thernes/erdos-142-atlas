# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `152e60e1c89e9947953fe10d7a226323757162a2`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `15e3f6b15be74a60be99697305f39597d643c48134b612ee0168d3dd710970e7`
- `BOUND_ZOO.csv`  
  `4cb42c1db9cb287d5c31d95d9d90b23e85c70d4e9029deadda8c6a6635a418f4`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `42c264a8b185d499af9115591781fa8a1a5f39a4d9d4781f4cca1736fc4f72af`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `bc61f18d23c675c72a66b919dfd0a03fff374d4584ae1fe2779a9757ab255f56`

**Manifests.**

- `MANIFEST.sha256`  
  `38e9c712d3cc3b544888a6d9376661aec3d8de9bf88eb03c05dff7a1f6176a54`
- `RELEASE_MANIFEST.sha256`  
  `568b01a92e24023c98fbad1094f85cfd0760d53a017f3a6f3c418abff4152b61`
- `data/MANIFEST.sha256`  
  `20359dfbfb9b06d035cc5f1f56268333d8858a0fb107a564377a4841154d39ce`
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
  `e860e2bdb618e196b093548d79e867118685eb404de5304fe3c4586b3f127bb4`

**Build environment.** `pandoc 3.1.11.1`, `XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`, `BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`, `Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
