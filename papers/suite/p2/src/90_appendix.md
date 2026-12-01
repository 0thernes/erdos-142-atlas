# Appendix A. Artifact digests {.unnumbered}

Each artifact behind this paper, with its SHA-256 digest at the build of release v0.3.7. Check with `sha256sum <path>` from the repository root at tag `v0.3.7`; `MANIFEST.sha256` lists every tracked file.

**Registers and generators.**

- `FINDINGS.tsv`  
  `57957892bd67f3b42fdc356d73ba92129ccce825fe53867521d0dd562230fed3`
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
  `7209f17c71a341b2fdb0e2f0e9c84317c180f53102155a91cc344806782dbcb7`

**Manifests.**

- `MANIFEST.sha256`  
  `345360744e0d2bee0d7143cbf3861d7a22744b273c401671005f87831a71ce1b`
- `RELEASE_MANIFEST.sha256`  
  `31cd6363ec0ca6fb2c8156ccd2f057cd3374ae3af54eec0697e5c72433da7f8c`
- `data/MANIFEST.sha256`  
  `224ba2b3d45816c50077275c1b0e63b73791dc747bb330b90880dbbd85f069c8`
- `grok-dossier/MANIFEST.sha256`  
  `f810cf0cc2d2b893638c38a66b8e3ca99754e91fe59a6fe3adb4bad1f544d603`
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
  `a6de0944d1d2cc2df2fc4e9672133c029a6110d39cdc415db1bde211c4efa032`
- `.github/workflows/ci.yml`  
  `819a8ebeb9ecd5acc6384494ddd0ba539cbaf378cd17a9096839d65656b8ff7e`

**Build environment.** pandoc 3.1.11.1; XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian); unavailable; Python 3.13.5. Build: `python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and graphviz).
