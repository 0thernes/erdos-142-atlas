# Appendix A. Artifact digests {.unnumbered}

These SHA-256 values identify Git blob bytes at source commit `7758e20a73540f5f42881b3e811824ff72dabb86`. The source commit identifies the input artifacts for this rendering.

**Registers and generators.**

- `FINDINGS.tsv`  
  `bb27ef20262b71d2a3dbe639a74bc894b1723760b5413b0fb61bd7a73a5290e0`
- `BOUND_ZOO.csv`  
  `480a34cf0a62215849b2762606483a52923e3dfc3183cdd4eb8e86a045e90f24`
- `ZONES.csv`  
  `2541a40ff3364a63a061f47b219dac1e57f64743a46657e88481335a8202a8d1`
- `PORTALS.csv`  
  `a854ce350d0c95f05cede1a328d947b069c55f74b57639f95a9c3d1cc7d52b5d`
- `scripts/gen_tables.py`  
  `8b606d52da840827ba8d1723d40370064bf59ff801dc794999c4069abae5d607`
- `lab/dedupe.py`  
  `b08f2e70d0286b2d78c0bd9160961b32d44c1209189634d222896a2c5084f00d`
- `lab/out/dedupe.json`  
  `1bea2b5b477a00157e8216a2d76df37517922fd931219a1568e595951e4fad5d`

**Manifests.**

- `MANIFEST.sha256`  
  `c3d7a3a9b4aae97acc54728eee8c869b95daab966b016122f7c584f5d15d6676`
- `RELEASE_MANIFEST.sha256`  
  `05232e91aa3b80584729792bd44b54bdb49445c8a85a04bf7821440dd31d0305`
- `data/MANIFEST.sha256`  
  `c1757404344c68d6c0a3912eaea011b68eefe02d58b57af71c0c975c4375d46f`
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
  `23df72e985fa92d56752caf0fd99f027589b97b1efd2d97565b13b1ec4d6ddd1`
- `scripts/novelty_gate.py`  
  `573830d928c69fa8114aed1c08ca5e48c2acd805ae1dd023904a7b2cd316e21c`
- `evals/citation_integrity.py`  
  `518f2e4d6da6dbd2f51bbe57a2eb902012423b54932333563986f894b5e51799`
- `lab/astra_audit/verify_grok_encoding.py`  
  `31a0838cc4b9fe7f55b970db5f3f935387f076c9419b66a8227299316a37cbc8`

**Audit.**

- `scripts/audit-repo.sh`  
  `5608dfc5d90ebd2cd2480b005c80496149071ccd5585e6d9943342d1661585a3`
- `scripts/audit-checks.tsv`  
  `a796c6915f26a2a22c0c2267e6af1acc106153663f807ea180f93a8b6087a032`
- `repo.yaml`  
  `45791bc20d73c81484e529e982dfb82de201ba50135f5f650c059a904ed4f844`
- `.github/workflows/ci.yml`  
  `ddb9501e549ea5330eb0837cb0951ee0a67d7b64c08aaa204db0cf84c2f4bbad`

**Build environment.** `pandoc 3.14`, `Tectonic 0.17.0`, `Graphviz dot 16.1.2 (20261121.0218)`, `Python 3.12.10`. Rebuild with `python papers/suite/build.py`.
