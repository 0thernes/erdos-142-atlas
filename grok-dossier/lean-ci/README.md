# Grok Lean CI with Mathlib (round 7, item 7)

This compiles the atlas's Mathlib-dependent Lean files **unmodified**. Each file is copied into `work/` and compiled against a pinned dependency set:
- formal-conjectures 72c0a4648ab62d881b1d133312509813a348d6fd and its Mathlib, taken from the Mathlib cache;
- Lean 4.33.1.

The workflow `.github/workflows/grok-lean-mathlib.yml` is optional (`continue-on-error`) and separate from `ci.yml`. Run `bash run_all.sh --list` here to print the source manifest used by the compiler and receipt checker. The checker requires one complete record for every listed source. The negative control must report Lean's type mismatch for `IsEquivalent.refl`.

The historical-findings module verifies the three-term Roth-number equality at every interval length and three statement conventions. It runs after its Mathlib prerequisites in the last wave. [Theorems and replay](../../docs/research/HISTORICAL_REPLAY.md)

Box run on 2026-11-30 (`results_box_2026-11-30.txt`): all 8 target files compile, and `TamperMustFail.lean` fails as required.

**Quarantined sorries** (8, none discharged; owners' files untouched):

| file | declaration | content |
|---|---|---|
| FV142BridgeA.lean:174 | `exists_free_not_summable` | A3 block gluing, elementary but unwritten. `summable_dyadic_of_erdos3At` and `variants_lower_of_erdos3` inherit `sorryAx` from it |
| FV142Variants.lean:81 | `window_three_refereed` | Behrend / Kelley–Meka window |
| FV142Variants.lean:92 | `window_three_of_raghavan` | Raghavan window (conditional) |
| FV142Variants.lean:97 | `limsup_rankin` | Rankin–O'Bryant |
| FV142Variants.lean:127 | `weakRatio_4096` | the r₃/r_m remark (see `grok-dossier/R3_RJ_REMARK.md`) |
| FV142Variants.lean:182 | `three_noPowerLaw` | needs the bridge `rothNumberNat N = maxCard 3 N` |
| FV142Variants.lean:187 | `three_noPolylog` | Kelley–Meka, not in Mathlib |
| FV142Variants.lean:192 | `three_noStretchedExp_outside` | Kelley–Meka / Behrend |

**Grok proofs (round 4, 30 Nov 2026 PT)** in `proofs/` (Grok-owned, compiled in the same job right after
the files they import): `GrokFV142A3.lean` proves the FV142BridgeA (A3) sorry and re-assembles bridge (a)
with no `sorryAx`; `GrokFV142Variants.lean` proves `FV142V.three_noPowerLaw`. Owners' files are unchanged,
so the table above still lists 8 quarantined sorries; 2 of them now have a kernel-checked replacement
waiting for the owner (`proofs/HANDOFF.md`). Box run: `results_box_2026-11-30_r4.txt`.

**Replay:** `cd grok-dossier/lean-ci && lake exe cache get && ./run_all.sh ../.. | tee results.txt && ./expect.sh < results.txt`
