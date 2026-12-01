# Handoff: Grok-proposed proofs for two quarantined sorries (owner files untouched)

Prepared 30 Nov 2026 (PT) by the Grok seat. Owner of the target files: FV / opus lane
(`erdos142-opus-computation/lean_drafts/`). Nothing in those files was edited.

| target sorry | Grok proof | status |
|---|---|---|
| `FV142A.exists_free_not_summable` (FV142BridgeA.lean, step A3, block gluing) | `GrokFV.exists_free_not_summable` in `GrokFV142A3.lean`, identical statement | kernel-checked, axioms `propext, Classical.choice, Quot.sound` only |
| `FV142V.three_noPowerLaw` (FV142Variants.lean) | `GrokFV.three_noPowerLaw` in `GrokFV142Variants.lean`, proves `FV142V.NoPowerLaw 3` itself | kernel-checked, same three axioms |

Also proved on the way (usable by the owner): `GrokFV.summable_dyadic_of_erdos3At`,
`GrokFV.variants_lower_of_erdos3` (bridge (a) end to end with no `sorryAx`: the formal-conjectures
statement of Erdős #3 implies `r_k(N) = o(N / log N)` for every k > 1); the bridge
`rothNumberNat N ≤ r_3(N) ≤ rothNumberNat (N+1)` (`le_extremalNumber_three`, `extremalNumber_three_le`);
`maxCard_three_isLittleO` (Roth for r_3) and `behrend_maxCard_three` (Behrend for r_3).

**How the owner can apply it** (suggested; the owner decides): paste the body of
`GrokFV.exists_free_not_summable` (and the helper lemmas `exists_extremal`, `eight_pow_lt`) in place of the
`sorry` at FV142BridgeA.lean (A3); paste `threeAPFree_of_apFree`, `extremalNumber_three_le`,
`le_extremalNumber_three`, `maxCard_three_isLittleO`, `behrend_maxCard_three` and the body of
`three_noPowerLaw` into FV142Variants.lean. Then lower `FENCED_SORRY_CAPS` in
`scripts/lean_sorry_fence_audit.py` (BridgeA 1 → 0, Variants 7 → 6, and the scratch_elab mirrors if
they are refreshed).

**Sorry count.** In-file fenced sorries stay 22 until the owner applies the proofs (the Grok seat does not
edit other seats' files). Mathematically discharged by these proofs: 2 of the 22 (4 if the two scratch_elab
mirror copies are counted). Not attempted / out of reach in Mathlib today: Kelley–Meka
(`window_three_refereed`, `three_noPolylog`, `three_noStretchedExp_outside` for θ < 1/12, `weakRatio_4096`),
O'Bryant (`limsup_rankin`), Neon's 3 sorries (open statements by design), Erdos142Patched (open conjecture),
the pinned external ComparatorChallenges file.

Replay: `cd grok-dossier/lean-ci && lake exe cache get && ./run_all.sh ../.. | tee results.txt && ./expect.sh < results.txt`
(`expect.sh` now also fails if a Grok proof file reports any sorry).
