# M03 / M18: scoped proof packets, 25 December 2026

Research by Alexander S. Donahue, AI-assisted. Eight results from the last-day M03 evidence sweep; no claim of world priority, peer review, or resolution of Erdős #142. No new M18 proof is asserted. All distinct mathematical regimes remain separate. Green–Tao 2012 finite field, Green–Tao 2017 integer, and the 2026 OpenAI paper are benchmarks, not displaced by these log-log improvements.

| Packet | Verified result | Boundary |
|---|---|---|
| [Reverse transfer](reverse-transfer/README.md) | 26 Lean reports; finite integer-to-F5 direct transfer loss and exact residue accounting | Analytic limiting loss distinct; no universal transfer |
| [Weighted GVN](weighted/README.md) | Four fresh kernels; D32→D21 weighted input, K=10102 vs 15400, C=2^66822 vs 2^72200 | Same integer log-log regime; analytical obstruction e<8; no D4 or GT record |
| [Adaptive](adaptive/README.md) | Two fresh kernels: K≤10101 pure exponent, tighter mixed bound 2^62785 D^10100(floor(log2 D)+1) | Within same log-log family |
| [Rank filter](rank-filter/README.md) | 14 named Lean reports, finite cubic rank/filter arithmetic and tensor suppression | Analytic spread proof for specific filter definition; no general spread refutation |
| [Density band](density-band/README.md) | Known r4(57)=28: 188942 RUP additions; q=1 all N, half-density N≥504 | Finite upper computational; Lean all-N conditional on external cap certificate; q≥2 open |
| [OAI rate audit](oai-rate/README.md) | Exact source-parametric eta = 1/(8 log2 K−1), small arithmetic certificates | Source trace not full external Lean replay; paper and literal linked Lean theorem distinguished; no allegation of invalidity |
| [Reset barrier](reset-barrier/README.md) | 22 Lean reports; exact finite p=65537 cap 270, reusable layer-cake; q2 blocks 1..155 eliminated | Finite upper external exact Python; analytic asymptotic reset barrier; q≥2 still open |
| [Relative mixing](relative-mixing/README.md) | 22 Lean reports; exact weighted collision and rank arithmetic; split rank spectrum | Analytic Q-measurable ≥2/3 α⁴, residual-conditional ≥1/2 α⁴; general mixing open |

M18 torsion: previous exact n=4 value 128 (pinned original project), n≥5 exact maxima open. Do not transfer bounds between F5, integers and Z/4Z without a proved bridge. See existing atlas source ledger.

## Reproduction

Install elan and Lean toolchains 4.35.0 / 4.36.0. From this directory, `python rebuild.py <packet>` for any table packet directory. It builds original Lean sources with `LEAN_PATH` set by script and runs fresh kernel checks; the historical packet receipts attest the previous fresh source/compiled-dependency replay, not a new isolated clean rebuild of all imported sources at publication time. Baseline owner-authored proof dependencies are included where required. Python 3.12 is recommended. From the weighted directory, run `python cube-thinning-replay.py`. Run `python independent.py` in reset-barrier. Its q2 replay needs the externally credited witness file from https://oeis.org/A003003/a003003.txt saved as `oeis-witness-candidate.txt` (not redistributed). In density-band, install `python-sat`, then run `python replay-rup.py` from that directory (reconstructs CNF independently and checks the DRUP additions). Both C++ search sources provide independent exploration of the same cap, without replacing proof checking. Do not run a search on the existing certificate in place; it can overwrite artifacts. The finite RUP certificate is included as plain text. OAI third-party code and paper snapshots are deliberately omitted: use pinned external source references in the OAI packet README. No raw build logs, private machine paths, executables, or proprietary source documents included.

`ORIGINAL-SOURCE-HASHES.json` records the original receipt-bound inputs before UTF-8 LF normalization and README scope edits. Individual `receipt.json` files are historical evidence metadata: their hashes include omitted build logs/compiled artifacts, not distributed here. `SHA256SUMS` pins actual files in this publication bundle. Check with `sha256sum -c SHA256SUMS` on a clean checkout before replay. These checks establish exact byte provenance, not peer review or novelty.
