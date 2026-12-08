# lab/pg3_sos_rook_chain: Maker-Breaker 5-AP finisher for N = 34 (UNRUN)

`mb_k5_n34_finish.cpp` is a scratch exact-search program (bitboard game solver with canonical reflection, a 2-ply fork pruner and one 2^24-entry transposition table per thread, OpenMP). It was rescued unchanged from Alex's Antigravity/OpenCode scratch folder (`Erdos 142/lab/pg3_sos_rook_chain/`, last modified 2026-12-07 01:00 PT, SHA-256 `2f4aa4a66a6cc676dfc2834d0464598080fc8cdcce6eda527d2533b2f381839f`).

## Status (checked 2026-12-08, US Pacific)

- **Compiles cleanly:** `g++ -O2 -std=c++20 -fopenmp -Wall -Wextra mb_k5_n34_finish.cpp -o mb_finish` gives no warnings (g++ on Ubuntu).
- **Self-checks pass:** the eight built-in k = 3, 4 checks (`ALL 8 EXACT k=3,4 SELF-CHECKS PASSED!`) run in well under a second.
- **The N = 34 search was NOT run to completion here.** The default run needs up to 3.5 billion nodes per opening. A 100,000-node smoke run on opening 9 timed out, as expected. **This directory claims no result for k = 5, N = 34.** The atlas's own register entries `CD27B5` and `MS23B3` (`31 <= M_BF(5) <= 34`, 17/17 openings) come from other programs (`lab/v023_frontier_chain/`, df-pn). This finisher is an earlier scratch attempt and is not needed for those entries.
- The header names a receipt file (`receipts/mbf5_n34_12of17_receipt.txt`) that is not in this repository, so the "12 of 17 openings done" claim in the header is **unverified**.
- Label: `computer-assisted` code, **unrun** for its headline target. It is not a certificate, and Lean does not check it.

Run it yourself: `./mb_finish 34 <node_cap> <tt_pow2> [openings...]`. The default is 5 threads at 2^24 entries each, about 2 GiB.
