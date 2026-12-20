# Grok Lean CI with Mathlib (round 7, item 7)

### Named dependency audit

After the Linux compilation and receipt checks below, run
`python3 -B test_named.py` and
`lake env python3 -B check_named.py` here. The second command loads
nine compiled modules from the fresh work directory and prints the axiom
dependencies of 16 declarations, including the lower sandwich bound,
Theorems 5.3 and 5.5, the exact Roth bridge, both versions of A3 and the
distinction between U and UFull. The expected names are listed in
[the checker](check_named.py). Dependencies are limited to propext,
Classical.choice and Quot.sound. Missing, repeated or extra lines fail
the check. The query leaves the original Lean sources unchanged.

The report tests transitive axiom use. A theorem proved from numerical
hypotheses still needs evidence for those hypotheses. In particular,
a particular small-interval optimum can still need a separate certificate.
The [weighted recursion](../../docs/research/interrupted-audit/FullLimit.lean)
gives a general finite upper estimate and the limiting full value directly.

### Type checks for the interval papers

After the named audit, run the following in this directory.

```sh
lake env python3 -B check_full_ci.py
python3 -B test_statements.py
lake env python3 -B check_statements.py
```

The first command checks the real pair lift. The second exercises the
[packet hashes](../../docs/research/interrupted-audit/RawCount.txt) and
report parser, including rejection of modified files. The last command
builds the two count proofs and [16 independently written theorem
statements](../../docs/research/interrupted-audit/AtlasStatements.lean)
in a fresh directory with warnings treated as errors. Lean must accept
the actual proofs at those types. For instance, the interpolation claim
uses the raw count and the infimum excludes length zero. The negative
controls reject a proof of True, an infimum including zero and a swap
to the restricted relaxation.

These checks share lower-level definitions, including the atom and
pair expressions. Their mathematical interpretation still needs review.
The receipts identify the reviewed files by digest. They are not signatures.

### December 1 Windows import checks

**Proof-checked.** The Grok period-27 and period-52 plateau computations compile using only Lean core. The four printed cyclic-avoidance declarations depend on `propext`. The compiler used 0.637 GiB of peak job commit. **Verified.** The original Opus vacuity file also compiles with imports for its finite sets, asymptotics and ring tactic, at 2.664 GiB peak. Its definitions and proof bodies are unchanged. Both runs used Lean 4.33.1 and the existing 5 GiB headroom reservation. The original, broader imports and their recorded outcomes remain available at revision `c82f597`. [Historical replay](../../erdos142-opus-computation/lean_ci_windows/windows_mathlib_replay_20261201.json)

This compiles the atlas's Mathlib-dependent Lean files **unmodified**. Each file is copied into `work/` and compiled against a pinned dependency set:
- formal-conjectures 72c0a4648ab62d881b1d133312509813a348d6fd and its Mathlib, taken from the Mathlib cache;
- Lean 4.33.1.

The workflow `.github/workflows/grok-lean-mathlib.yml` is separate from `ci.yml`. It reports failed checks directly. No branch protection setting is changed. Run `bash run_all.sh --list` here to print the source manifest used by the compiler and receipt checker. The checker requires one complete record for every listed source. The negative control must report Lean's type mismatch for `IsEquivalent.refl`.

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


## Log-concavity arithmetic on Windows

**Proof-checked.** The six coefficient triples in `GrokLogConcave` violate the log-concavity inequality. The module also checks the six recorded maximum sizes and the implication for every row of its coefficient list. Those size checks read the deposited table. Coefficient enumeration remains a separate computation. All eight theorem statements and both definitions agree with the earlier source. The six individual inequalities and the size-list equality are axiom-free. The universal implication uses `propext`. [Lean source](proofs/GrokLogConcave.lean) · [Coefficient and SAT comparison](../certs/check_lc_certs.py)

**Computer-assisted.** The December 1 production replay failed to read a compiled Mathlib file with a 6.671 GiB cap. A single-source repeat reached a 7.348 GiB cap and reported a different file-read error. Both named files could be read separately. The arithmetic needs only Lean’s `Init` library. On the pinned Windows Lean 4.33.1 toolchain, the reduced import elaborated in 2.1 seconds at 0.541 GiB peak with a 2 GiB cap. A separate `leanchecker GrokLogConcave` run passed. The historical 23-source receipt records its original run. [Dated replay and axiom outputs](grok-logconcave-windows-20261201.json) · [Historical production replay](../../erdos142-opus-computation/lean_ci_windows/windows_mathlib_replay_20261201.json)
