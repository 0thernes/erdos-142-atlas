# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `03b6b0d5292375b9037ee698c0baef6e1590b0ef`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `324bdca836d549222a1f3c80ee3e5abfdec58452fc7b85440dcfcf3a44db8aad`
- `BOUND_ZOO.csv`  
  `969ce1827e7c96192b2f7772b5fab7347adfbb553ccd5abcbd2c7b000242c27b`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `96ce58cea31b2c20eb9c44ec908000061a5dcc2e6f47db1c541e2121b64bde7a`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `c5544f4b41ac1444a2b057ad5f870d52e09de38941b7c7d7bf3533cfdf33de3b`

**Manifests.**

- `MANIFEST.sha256`  
  `bdd0a11fac6c49bd14cdbfb433ae29e4a6b260f475f4abbc76074ae836d31720`
- `RELEASE_MANIFEST.sha256`  
  `592022c8555b583bcce5b9ff6a6b511527c58b5a241dbe299889e35629ba93bc`
- `data/MANIFEST.sha256`  
  `5a9c6e3b60387ab38cf9c605b1345295ec50d88f0bf6fd39ff06f3389552a2fd`
- `grok-dossier/MANIFEST.sha256`  
  `7552bbf67a9f03548090942c42441d7d67587a8d8c3de5e732d55e9072de9121`
- `grok-dossier/lab/MANIFEST.sha256`  
  `4be0a840c19c030263142707138d405088ede22db31ac2060589b7bc3fbf09c1`

**Verifiers.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `9c0614d94c410afaae5cd3f78fd1d8793ca8378ac0dca560d9e0ba4ff8b4b282`
- `grok-dossier/beta_ladder/verify.py`  
  `d5029d8aadbbce730227986974c1f347a62315a3d01c79bc15dfe96f7053baff`
- `grok-dossier/beta_ladder/verify_k.py`  
  `1b53e1427adad96a05bfa172b7028172bc4ba93ec8c3e7ca2c21cf61f0aa9397`
- `scripts/lean_sorry_fence_audit.py`  
  `23df72e985fa92d56752caf0fd99f027589b97b1efd2d97565b13b1ec4d6ddd1`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `2da7fd997c7fa4f7a28ddde40fc1a28ba886a41ddd9d99a7d55287adb77befe0`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `5608dfc5d90ebd2cd2480b005c80496149071ccd5585e6d9943342d1661585a3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `32c8816ed391574fa8f433235317a640093ea8ad2277578c53cd71b14e111225`
- `.github/workflows/ci.yml`  
  `78566d7cccb7050b9de07c81b1963a8ae4453cac35e7cd8b5296f357945e189a`

**Build environment.** `pandoc 3.6.4`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
