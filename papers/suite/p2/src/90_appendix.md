# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `0a9fde810e617c2afc3790e1eb54ebf788281f57`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `94f84df7b4667d28d8dfb25f26768cb887e2ab8f405b53a53eaabf3519b28d8e`
- `BOUND_ZOO.csv`  
  `82bf203f79f9474afb7e60706ea11884bc37812858efdcb8c858feaa22a82d93`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `2d40320aff86f2f1243d6b3d1c09915313a5bf89a3f58a758a87e5ad73e9bccd`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `0df63759c30ab659397e0e5bcf972c62bf58fa80fa376d7abc87f991a01fe333`

**Manifests.**

- `MANIFEST.sha256`  
  `68e1c26d66f9d3719a6423e117c8c0d1d40a7d6eb15b55da21653844b2447690`
- `RELEASE_MANIFEST.sha256`  
  `bd0374a642f52b9fcdcb1a25c2e1f175707e00603f80d93448d0d919a1122b76`
- `data/MANIFEST.sha256`  
  `faac19a42a3bc7640cdcc8daa96b52e680ecb9a2d714f0596d4f5f9991beb434`
- `grok-dossier/MANIFEST.sha256`  
  `3cceb0b161d8cc7682f300e36c9ddd258fcaad7c77daec8eb9cb59d42e8fd923`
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
  `e52bab8a22861b352bb74dfad5ce5a7b13ca6216c0ca3b35f6c796c479f67915`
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
  `4876c0967b2791e95595d51700adc7d7e8ece08c609a9b344c7267d8df5cb366`

**Build environment.** pandoc 3.14, Tectonic 0.17.0, dot unavailable, Python 3.12.10. Rebuild with `python papers/suite/build.py`.
