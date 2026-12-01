# Appendix A. Artifact digests {.unnumbered}

Each artifact behind this paper, with its SHA-256 digest at the build of release v0.4.0. Check with `sha256sum <path>` from the repository root at tag `v0.4.0`; `MANIFEST.sha256` lists every tracked file.

**Registers and generators.**

- `FINDINGS.tsv`  
  `3a01a219246542da6a72867387dc1d2860b933fb12d26237621474e8b3b6413e`
- `BOUND_ZOO.csv`  
  `efd79007227fad8b41dffc7742a2ad472a89da4fc8ff3dc998bc537a64a8ff74`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `b93362dcd0ea358ecac1ae28e8fe5ab23a2a5f4011fbbb8209ce2a8df865b7a4`
- `lab/dedupe.py`  
  `69bfc08682d743f6f00d4c38c470f1c1c742a60c9d3b28e10f73922e6d9e50f4`
- `lab/out/dedupe.json`  
  `7d658e1651663a91017caa1d996baf30ddcbc37948b3ee9ee6eeb9a0a4ffc4bd`

**Manifests.**

- `MANIFEST.sha256`  
  `96126c2e880b744daa7ab6ec2a775c4db3758ef0518fb7ad1a88f736bf611692`
- `RELEASE_MANIFEST.sha256`  
  `1c0176ff1e8ab776ea724e05fb37d0caa9f8386d4be5f1c07576201549f446ca`
- `data/MANIFEST.sha256`  
  `cbd655010e191db616f3d33e4adb8eac4f9329e16f6c6fb3cb6adbaa4efb9465`
- `grok-dossier/MANIFEST.sha256`  
  `1674662257b9706deef362fe70715bf6da860f09798f3f96689eca10568d4127`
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
  `f70c6d9b49da440963c10b8f1ac87eceeb2235fb4e2876f57064909a8b8a4fd8`
- `scripts/novelty_gate.py`  
  `2e56d616393f08f11eb164d60c4f2495b6a08fa7a0b7d375413d3170cbeaa74c`
- `evals/citation_integrity.py`  
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `3287a1ece0ab194eebbe60ed5046da7836f8df0fe5e37f8264e55ebc2f5bf381`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `45791bc20d73c81484e529e982dfb82de201ba50135f5f650c059a904ed4f844`
- `.github/workflows/ci.yml`  
  `819a8ebeb9ecd5acc6384494ddd0ba539cbaf378cd17a9096839d65656b8ff7e`

**Build environment.** pandoc 3.1.11.1; XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian); unavailable; Python 3.13.5. Build: `python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and graphviz).
