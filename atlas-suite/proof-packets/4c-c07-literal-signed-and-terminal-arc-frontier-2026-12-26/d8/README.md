# Repeatable nine-history prefix-shift construction
Private proof packet, 26 December 2026.

A light targeted SAT search on equal-weight history layers identified nine weight-three histories at depth eight in the maximal contiguous architecture with variable prefix shifts in {0,1/6}. The explicit witness is witness.json. The optional discover.py optimizes the shift assignment for this fixed family (requires python-sat with Cadical); it only prints a candidate, never modifies the sealed witness. Neither discovery solver nor a claimed UNSAT result is used in the mathematical certificate.

verify.py directly derives the primitive affine circle AP coefficients and integer-scaled open Minkowski intervals for all 36 repeated-endpoint pairs and 84 distinct-history triples, including the 38 two-high-first cases. All possible negative-first triples have actual blocked intervals. Equal total high count gives common boundary maps; block repetition composes independently, proving exact head volume (9/2048)^m. The existing fixed-block signed-height transfer is invoked only with an explicit terminal and compact-trim step-tube argument. It yields a weaker-than-known coefficient sqrt(log2(2048/9)) ~2.798, not a record or sub-two. No end-to-end Lean claim.

Pinned companions:
- Dot-C07-HistoryTerminalCoding-2026-12-26 SHA2eb838f7d89e6d08655a23abb5bbe3cfd2ba000c24fc119da5f560736550c2d0: actual primitive lifts, signed-height transfer and threshold.
- Dot-C07-PrefixShiftPalette-2026-12-26 SHAe911fd723e9ed9b1b603071f439f4e3e6f55598be83a6aff48c8004dab39f233: prior local cap-palette analysis.
- Dot-C07-PrefixShiftPalette-IndependentReview-2026-12-26 SHA2c01da343ff1e989e9cfe0c5b69a57203d88e696b123bf487af1e551a82ceaa9: correction of prior countermodel scope. Earlier common regular shifts meant the last-row {0,1/6} example was not a globally two-valued palette; this independent addendum supplies actual pure two-value prefix-specific early shifts, preserving earlier source bytes.

Replay: python verify.py --compare result.json. Prior companion folders must be present as siblings. Standard-library arithmetic only.
