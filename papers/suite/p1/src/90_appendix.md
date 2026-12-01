# Appendix A. Artifact digests {.unnumbered}

Each artifact behind this paper, with its SHA-256 digest at the build of release v0.4.0. Check with `sha256sum <path>` from the repository root at tag `v0.4.0`; `MANIFEST.sha256` lists every tracked file.

**Table 5 (Grok certificates).**

- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N17.json`  
  `013f4ab5f57e82a12f470085f78fd52d0fee7e3c3374b547cc55a55321425c56`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N20.json`  
  `caddcef46bf89d1a64f236f926764d6d3af5c64b91439b5fdd4ebb83c5f4e99d`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N21.json`  
  `9a305ed5dbff536c53a38e21fa5f89e5aa52ed67c2a675f0886e1141c7b591eb`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N22.json`  
  `256c2e99c5a54545e64b2d8a6bf63afc1cdaac9dbdd7a45c34256670d774e623`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json`  
  `ac9415ad8090ea76145d9ec59e32071b24a856ed93ec8fb8ac282e606cc96693`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N24.json`  
  `1b4525deaa7156c32aa624ae43b53ecdc9f290d19fb067c9d20881a8d809e6c7`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N25.json`  
  `b8796ad8e0029c1bc2b2d5d5275f8e0b90f817a96efd202d1ce01e80fe2cf2b7`
- `grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json`  
  `6009b6ba5759e569d45181253dcae8c5c6302bc27bcf1e06266415f643b31188`

**Table 5 verifier.**

- `neon4-dossier/lab/verify_sa_round2_certs.py`  
  `b1276f341a5bddf32dcbcefc569acdf0116148de06498a94026b3ade77be7f2a`

**Tables 1-2 (beta ladders).**

- `grok-dossier/beta_ladder/ladder.json`  
  `b51f740d10218a8cd5d734bc49dae55e7b457021ed861ca2bc8c188359f4697a`
- `grok-dossier/beta_ladder/k_ladder.json`  
  `26b37ccb54df04c54227842073ab17fae8f73880e7065eea08f28fccb88ce3fb`

**Table 6 (top coefficients).**

- `papers/suite/data/lc_table.json`  
  `496d1f41f1f7de09a6a2b0f9994cb40209941912c3af24f5baa48174b0876c28`
- `grok-dossier/tsotchke-lab/results/c_lc_a.out`  
  `ad5e600f3dfecec5a63e23425a852200d03153221413328d3b25d5cfafaa922b`
- `grok-dossier/tsotchke-lab/results/c_lc_b.out`  
  `24dbb02bf9ff92e90c6ba72e4ff06a8bd415cf00645d8b93e112c0cf92e7fc67`
- `grok-dossier/tsotchke-lab/results/c_lc_rerun_65_86.out`  
  `451514cc24d2cb27eb5ac2e4c2a2a095c98cb6034647ff0fb587ae5e7b66f270`
- `neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`  
  `6dfff11721b86db4a622d99745108f145b3f06b9820fd31b9c6b38348c628244`

**References.**

- `papers/suite/tools/refs_verified.json`  
  `4f65f568e983af3e294904296b472b4b08a5359e10f2b3aae226c8fd08f23198`
- `papers/suite/common/refs.bib`  
  `fed05e395814fb5baa881428cb57666aee25747d6ab0c711c7f517aac4aa5c65`

**Build environment.** pandoc 3.1.11.1; XeTeX 3.141592653-2.6-0.999996 (TeX Live 2025/dev/Debian); unavailable; Python 3.13.5. Build: `python papers/suite/build.py` (pandoc + citeproc to Markdown and to PDF through XeLaTeX with TeX Gyre Pagella; figures by matplotlib and graphviz).
