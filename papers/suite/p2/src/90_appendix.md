# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `f0d2e0eb68acb27a60d285eac8c04f77c5427284`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `f41aa8e77155bfe2468bd214b7a81de2c48daad18e80c81141527d48998b6b57`
- `BOUND_ZOO.csv`  
  `d6d246e1a105b8e34eef6a6de568995c1dd89c7a101925d2351141528384e8b6`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a7f6a59579edf21da172a1d0b453b5187f8ee3f95deb0692565b2e8f8fc35358`
- `scripts/gen_tables.py`  
  `cb0f2654d34fb2e5a5aa1269ae2d122bae61f8be50eb9a45c3f44e4d3fd3768c`
- `lab/dedupe.py`  
  `b6f4d893acb0023034677030573d17ebb6ba835c21dffbb1c2f9e7bafeefa1f8`
- `lab/out/dedupe.json`  
  `1a62e04e6d429385dd9ae426b4ea52b0adada312d4fdc60f4eac1f7a115cefee`

**Manifests.**

- `MANIFEST.sha256`  
  `ef9100c4c5658452e364af42a43bbc5861d6a4854bc7a15b9731f7f3642cf022`
- `RELEASE_MANIFEST.sha256`  
  `a4596ae67691e78a3e1281eab80ebb872fcf99f610678e171f643a4291e75a0d`
- `data/MANIFEST.sha256`  
  `fb7f3cf6ae5c8ec377083ef7a98f22889220cd1f908c3704960f018b61ca4fa3`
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
  `3fa1ec65ee1a73773d5d51ffb3bf14c03b017c9fbdb493487b5b8c10febc24b3`

**Build environment.** `pandoc 3.1.11.1`, `XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian)`, `BibTeX 0.99d (TeX Live 2025/dev/Debian)`, `Graphviz dot 2.42.4 (0)`, `Python 3.13.5`. Rebuild with `python papers/suite/build.py`.
