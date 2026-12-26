# Mixed maximal-head parity-adaptive cap embedding
Private mathematical audit, 26 December 2026.

The earlier mixed-shift bound left a narrow unresolved region above 1/sqrt(2). This packet closes that architecture: at small shifts, encode the high branch by its preceding high-count parity in F3; at other shifts encode high by a fixed symbol. The two low symbols are precisely the remaining symbols. Sequential decoding gives exact branch weights. Every physical blocker contradicts the ternary AP condition, including two-high exceptional rows and three-high small rows. No fixed parity partition, restriction on the shift schedule, or product independence of history choices is needed.

The paper proves the all-depth rate V < (689/1000)^d and the separate finite-block inequality V ≤ 2^(-(d+1)/2). Uses the cited Ellenberg–Gijswijt cap bound and prior exact physical routing/finite-mask proofs. The finite threshold is the signed block-transfer threshold with one terminal dimension. It is NOT a lower bound for global C4c or a new record; it rules out strict sub-two in the maximal contiguous fixed-shift history-only terminal architecture requiring negative-first-carry exclusion. No theorem of end-to-end Lean or external acceptance is claimed.

Primary mathematical source: Ellenberg–Gijswijt, Annals of Mathematics 185 (2017), 339–343, Theorem 4, https://doi.org/10.4007/annals.2017.185.1.8.

Prior packets (exact SHA256 of SHA256SUMS, all member hashes verified by verify.py):
- Dot-C07-HistoryTerminalCoding-2026-12-26: 2eb838f7d89e6d08655a23abb5bbe3cfd2ba000c24fc119da5f560736550c2d0
- Dot-C07-HistoryTerminalCoding-ShiftExtension-2026-12-26: 085e462e4e7c3b824a3e1ac0cb38ed6a45509454e1a5fd6586c0c27bd814691a
- Dot-C07-HistoryPairCoding-2026-12-26: ffbd369988e0abd63518296cafef61f88b337ec40b82406fcbfd1fd730e5885e

The verifier directly computes primitive coefficients and signed 12-scaled open interval tests, rather than calling the previous blocker automaton. It verifies every ternary AP in every schedule of small/exceptional/regular representative shifts through dimension four; repeated histories are included. It also tests the small-shift boundary and all blocker-code combinations for small preceding counts, 1000 seeded longer triples, exact integer finite and asymptotic density bounds, and an explicit failure of static high encoding at a small HHH blocker.

Replay: python verify.py --compare result.json (from this folder, with the pinned companion folders as siblings).
The finite checks corroborate but do not replace the general mathematical proof.
