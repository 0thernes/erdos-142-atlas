# Grok Lean CI with Mathlib (round 7, item 7)

This compiles the atlas's Mathlib-dependent Lean files **unmodified**. Each file is copied into `work/` and compiled against a pinned dependency set:
- formal-conjectures 72c0a4648ab62d881b1d133312509813a348d6fd and its Mathlib, taken from the Mathlib cache;
- Lean 4.33.1.

The workflow `.github/workflows/grok-lean-mathlib.yml` is optional (`continue-on-error`) and separate from `ci.yml`. Run `bash run_all.sh --list` here to print the source manifest used by the compiler and receipt checker. The checker requires one complete record for every listed source. The negative control must report Lean's type mismatch for `IsEquivalent.refl`.

The historical-findings module verifies the three-term Roth-number equality at every interval length and three statement conventions. It runs after its Mathlib prerequisites in the last wave. [Theorems and replay](../../docs/research/HISTORICAL_REPLAY.md)

Box run on 2026-11-30 (`results_box_2026-11-30.txt`): all 8 target files compile, and `TamperMustFail.lean` fails as required.

The current Mathlib manifest includes seven admitted declarations in the variants draft.

| file | declaration | content |
|---|---|---|
| FV142Variants.lean:81 | `window_three_refereed` | Behrend / Kelley–Meka window |
| FV142Variants.lean:92 | `window_three_of_raghavan` | Raghavan window (conditional) |
| FV142Variants.lean:97 | `limsup_rankin` | Rankin–O'Bryant |
| FV142Variants.lean:127 | `weakRatio_4096` | the r₃/r_m remark (see `grok-dossier/R3_RJ_REMARK.md`) |
| FV142Variants.lean:182 | `three_noPowerLaw` | needs the bridge `rothNumberNat N = maxCard 3 N` |
| FV142Variants.lean:187 | `three_noPolylog` | Kelley–Meka, not in Mathlib |
| FV142Variants.lean:192 | `three_noStretchedExp_outside` | Kelley–Meka / Behrend |

The Grok seat supplied a proof that divergent dyadic densities yield an AP-free set of divergent reciprocal sum.
The active Opus bridge incorporates that proof at `FV142A.exists_free_not_summable`. The Linux receipt
checker requires zero admitted declarations and zero `sorryAx` dependencies in the bridge's axiom
queries. Its conclusion about the extremal function assumes the reciprocal-sum statement of Erdős #3.
The Grok seat also proved `FV142V.NoPowerLaw 3` in a separate module. The variants draft retains its
original admission. [Grok proof and original handoff](proofs/HANDOFF.md)

The 1 December Mathlib audit elaborated a copy of the integrated bridge as
`FV142BridgeAPatched.lean` with Lean 4.33.1 and Mathlib `0df444a`. Its nine axiom
queries each report `propext`, `Classical.choice` and `Quot.sound`. The declarations,
tactics and indentation in that copy and its BridgeB prerequisite match the active
source after comments are removed. [Recorded axiom queries](bridge_a3_scout_axioms.txt)

**Replay:** `cd grok-dossier/lean-ci && lake exe cache get && ./run_all.sh ../.. | tee results.txt && ./expect.sh < results.txt`

The Linux replay at `1627f2b` compiled the integrated `FV142BridgeA.lean` and the original `GrokFV142A3.lean` with zero errors, admission warnings and reported `sorryAx` dependencies. The receipt check accepted all 23 expected outcomes, including the intentional type error. [Compilation and receipt log](https://github.com/0thernes/erdos-142-atlas/actions/runs/46768671000/job/143076102641)
