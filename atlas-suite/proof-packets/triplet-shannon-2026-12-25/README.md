# Scoped proof packets: 4a, 4b and Shannon capacity (2026-12-25)

Eight validated independent modules / 70 named axiom reports. These are **proof components**, not new complete asymptotic proofs, unconditional leaderboard records, exact constants, external acceptance or novelty claims. The recorded separate fresh replays use the same Lean kernel and are not independently implemented kernel checks. No raw private construction tables are redistributed.

## Build and reproduce

The original finalized source and axiom logs are included (UTF-8/LF normalized); original hashes and normalized hashes are kept separately in `receipts.json`. For each module, use the listed Lean version and matching dependency environment and run `lean -o Module.olean Module.lean` from its directory; check each printed axiom report. Only `propext`, `Classical.choice`, `Quot.sound` or axiom-free reports were present. For modules using Mathlib 4.35.0-rc2, the original context was `0thernes/erdos142-sarkozy-4b-lean-palomar` at `5a83f4174578c242ff3ea9373c2d4b9e406a9ffb`, Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. For the 4.35.0 modules, use a matching Mathlib 4.35.0 installation; the exact original dependency revision is not asserted in this packet. The imported 4b modules must be built before `RefinedCrossing` and supplied on LEAN_PATH. ShannonEnvelope likewise requires the built pinned Wave8Apex import. No standalone claim for imported modules.

### Public dependency pins

- 4b RefinedCrossing: [0thernes/erdos142-sarkozy-4b-record at 9ad73e0908d0034d562f1b952fc0cb7c3eb7cae8](https://github.com/0thernes/erdos142-sarkozy-4b-record/tree/9ad73e0908d0034d562f1b952fc0cb7c3eb7cae8), `lean/Sarkozy4bRecord.lean` and `lean/BinaryReturnCrossing.lean`; public finite data `verification/allN/portable-reference-replay.json`, SHA-256 `30bda7a1c024b59301a4911253bedda8c12ffd26205d820b7b6737b9684ce0c0`. The module verifies a finite mass crossing, not nine refined moment/log/power inequalities or all-N CRT transfer.
- 4b Paley: [Wave8Crowns/SarkozyIntervalMomentCRT.lean at 416486b01fa50e87ffe1b598c9950ddb176c395f](https://github.com/0thernes/erdos-142-dp1-behrend-sarkozy-crt-ag3-and-sa-duals/blob/416486b01fa50e87ffe1b598c9950ddb176c395f/Wave8Crowns/SarkozyIntervalMomentCRT.lean), blob `f383973d320d7f8dc88a61fcc8e7592dd491af61`. The final build has one warning about a deliberately unevaluated large exponent; nine named reports and fresh local replay passed.
- Shannon [Wave8Apex/ShannonAll1Mod4AndErdos160.lean at 6cce9ab00295e10af274169f1ddad9408330c025](https://github.com/0thernes/erdos-142-kelleymeka-f5-gt12-nilbohr-allk-sa2-lasserre-and-shannon-1mod4/blob/6cce9ab00295e10af274169f1ddad9408330c025/Wave8Apex/ShannonAll1Mod4AndErdos160.lean), blob `3c96d9797532215451081b343f0d8f3617b27303`, SHA-256 `8060fc7be1de0e1283ae5699d5cb8980ac849c917e99f63e1b3d57f4871113f9`. The existing theorem supplies the independent-set size, not a capacity upper bound. Exact arithmetic replay previously checked 104 polynomial identities, 100,000 q values and one negative control.

See `receipts.json` for individual theorem boundaries. The 4a conditional numerical trial and raw Lu tables are deliberately omitted; 4b's large indexed finite witness files are not copied. For the three public catalogue leader decimals, inspect Tao's catalogue revision `0252d21c8a4dc44298e489a7945e2aa716ed4b7d`; asterisked numerical leaders are not exact determination or blanket independent formal verification.

## Arithmetic replay

- `python shannon/ShannonEnvelope/replay.py /path/to/pinned/Wave8Apex/ShannonAll1Mod4AndErdos160.lean` checks the exact polynomial coefficients, witnesses, rejected next-millionth control and pinned input digest.
- `python 4b/PaleyProductBarrier/replay.py /path/to/erdos-142-dp1-behrend-sarkozy-crt-ag3-and-sa-duals` extracts the already-published chains from the pinned Git object, checks the pairs and six powered inequalities with negative controls. The raw chains need not be copied.
- RefinedCrossing includes the exact receipt from its original source-aligned replay; the large external word files remain in the pinned public repository.
