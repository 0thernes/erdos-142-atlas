# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `6058e1283a034f41d53f94a0e2654e6ea55419f6`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `77a3bb3eb4fb53c6e630397fa16dd6249c211034e5256c8327a3cfa44423d3f8`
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
  `dffedb635acbccd6c16b75066674f30b73257485f4f7c0299afab63e56561890`

**Manifests.**

- `MANIFEST.sha256`  
  `a9a9753ed1d45853a794f364ac129be7380f14c2732dc03e8ce210bcf1d37933`
- `RELEASE_MANIFEST.sha256`  
  `6df96ce3019f833dc1af0403e92022a0f754a91f791355216f1ca8e4b8cbf9bf`
- `data/MANIFEST.sha256`  
  `36c8448db90a154f4534829c08efbd18bda23a50acdbd20e68ce8f7a67405348`
- `grok-dossier/MANIFEST.sha256`  
  `6bf1a9f0c08aa8b85f5f8a111141002f9401e9aadae7d0d96325d3e2705b1d73`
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

**Build environment.** `pandoc 3.1.11.1`, `XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`, `BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`, `Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
