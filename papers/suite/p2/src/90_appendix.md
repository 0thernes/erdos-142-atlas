# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `ae12290b723ebd81cfcf7bad089233556026c4bd`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `284b4fbcab603aa1109b3ee5eb6843048a7eb188e0abe1268cc74e71ff9f9e23`
- `BOUND_ZOO.csv`  
  `f3d7015054018f50823ef8b022ab527ee73ee10b7f3e885d554ed08c3f0baf9e`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `0a7a097de74a6594974a2cf31bee23aad4fc5cadcde7c3884f9d325dad01ab16`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `2a5d0b48a29e3c3d5feb59ba78e115935a3442be89bcc00164b56cc6c03ade32`

**Manifests.**

- `MANIFEST.sha256`  
  `0549524c50bc8281c211342fc097799548d45d3f1730429ee1b243ddd724bfab`
- `RELEASE_MANIFEST.sha256`  
  `d838679bc872f5ca0f9ee96992657c62dc2ecb120aa45543903f66d3038c8db3`
- `data/MANIFEST.sha256`  
  `ddefa8db177fbedea5f2a5a50a4d043d7b2c8aa7a8933f6cae36fc5dbdf739ad`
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
  `b4b8153a41acff39ed4de22c3bf59c24b574d8c163beb8f58c4510f4caf9f87b`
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
  `4665f9b448ec6e6076f17ed2cd882285d5026f37fbe23532d08c39ecfdcb7e2e`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
