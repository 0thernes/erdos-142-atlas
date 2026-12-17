# December 17 review of the interrupted audit

Erdős #142 Research Dossier · 17 December 2026 · AI-assisted research record

[Historical scope](README.md) · [Proposal mapping](advances.tsv) · [Formal comparison](Escape.pdf) · [Replay data](calc.json) · [Selected logs](receipts.md)

All 127 reader proposals have a disposition at the group level. Of these, 55 occur only in the original queue, 55 only in deferred work and 17 in both. A proposal can occur under several headings. This accounts for 190 associations with 66 groups. Each decision below applies to its stated scope. The fixed-length asymptotic problem remains open.

## What changed

* **Four terms.** The [Lean proof](Escape.lean) answers T-07 for all periods under the nonzero-step convention. Each of the three exceptional cutoffs admits a periodic construction denser than every clean cyclic example with period above the cutoff.
* **Three terms.** The old cutoff-52 bracket is superseded. The replay at 52 and the period-65 witness give 14/65 through cutoff 64. The table of doubling ratios now runs through D = 32.
* **Five terms.** The verified bounds at 25 and 26 are 5/9 and 3/5. A search with a period cap cannot settle all periods.
* **Proof dependencies.** The [named Mathlib job](https://github.com/0thernes/erdos-142-atlas/actions/runs/50124359378/job/154554634522) checked 33 module outcomes and 16 declarations from nine modules. The separate quarantine includes a dependency on sorryAx for FV142V.window_three_refereed. The named reports give no blanket clearance of that file.

## Interpreting the calculations

For fixed length k and steps 1 through D, let β be the limiting maximum density. For slope p/q, give each one weight q−p and each zero weight −p. Enumerate admissible words whose nonempty prefixes have positive weight. If their weights are bounded by M, repeatedly delete a shortest nonpositive prefix from an arbitrary word until no such prefix remains. This proves q times the number of ones is at most p times the length plus M. A repeated legal word of the stated density proves the reverse limiting inequality.

[The new upper checker](prefix_upper.cpp) keeps sufficient history to detect every newly completed progression. For histories of width at most 64 it skips revisits at no higher score. Every positive continuation of a skipped visit is available from the dominating state with at least the same final score. At larger widths it traverses the tree directly. A resource limit returns an error. The 29 successful root calculations in [the data](calc.json) use one upper check per change of slope, supplemented for the five-term cutoffs. Each maximal constant segment is checked at its far end by a lower word. The larger deposited certificates at three-term cutoffs 39 and 52 and four-term cutoffs 22–26 were replayed separately.

**Cyclic convention.** For a period P greater than D, repeat any cyclic set avoiding all nonzero steps. Each required step stays nonzero modulo P, so the resulting word gives a lower bound for β. Consequently every such cyclic density is at most β. If a periodic witness attaining β passes every nonzero cyclic step, it attains the cyclic maximum too. We test that stronger condition for each three-term cutoff from 13 through 64 using the checked ladder. A nonzero step can give repeated positions. Requiring distinct terms would change this comparison.

[The independent census](prefix_counts.cpp) adds sites in increasing order. It forbids all possible third sites of a progression through any chosen pair, including midpoints and sites to the left. A set first contributes at length one past its largest site. It is maximal only up to the first available site. This computes all prefix tables in a single traversal.

**Source comparison.** [Sanders, Theorem 1.1](https://arxiv.org/pdf/1011.0104#page=1) prints a fifth power of the iterated logarithm. [Bloom, page 1](https://arxiv.org/pdf/1405.5800#page=1) identifies an error and gives a sixth power for that argument. [Bloom and Sisask, page 1](https://arxiv.org/pdf/2309.02353#page=1) discuss the exponent 5/41 within their note. These are textual checks. They do not establish priority or current publication status.

## Decisions

The classification describes the evidence for the specific review statement. **Verified** covers comparisons of records, source texts or finite data. **Computer-assisted** indicates a rerun of a mathematical computation. **Proof-checked** refers to the named formal statements. **Derived** marks an inference with the displayed inputs. **Reported** preserves a source with no new independent confirmation of its full claim.

| Group | Links | Classification | Evidence | Decision and limit |
|---|---:|---|---|---|
| DA-01 | 8 | computer-assisted | [Cutoff 27 for triples](../../../lab/astra_cyclic27/README.md) | The fresh traversal reached 79,685 positive prefixes including the root, with height 62 and maximum score 30. The period-28 word gives density 2/7. |
| DA-02 | 8 | computer-assisted | [Cutoffs 28–36](../../../grok-dossier/beta_ladder/ladder.json) | Recomputed the upper scores 136 and 182 at 28 and 29. Periods 29 and 37 attain 8/29 and 10/37 through their respective endpoints. |
| DA-03 | 8 | computer-assisted | [Cutoffs 52–64](../../../lab/cutoff52-64/README.md) | Replace the old interval with 14/65. Checked 236,797 checkpoints and the period-65 word through step 64. The maximum score is 466. |
| DA-04 | 1 | computer-assisted | [Early triple ladder](../../../grok-dossier/beta_ladder/verify.py) | Checked every stored lower word through 38. One upper traversal per change of slope and monotonicity cover all 38 cutoffs. This shares the positive-prefix argument with earlier work. |
| DA-05 | 2 | computer-assisted | [Cutoff-27 orbits](../../../lab/astra_cyclic27/orbits.py) | The closure on 2,218 states trimmed to two cycles of length 28. Multiplication by 23 relates their occupied residues. |
| DA-06 | 1 | computer-assisted | [Plateau rigidity](../../../lab/astra_step27/result.json) | Reproduced the tight core and 81 orbits. The 2,187 cyclic states give 1,309 other core vertices. The 126 peeling layers and at most 1,389 component changes give 1,515 off-cycle edges per tight run. The measure and aperiodic deductions are separate. |
| DA-07 | 2 | derived | [Cyclic comparison for triples](../../../lab/astra_prefix_crosscheck/cutoff39.md) | At each D from 13 through 64 the checked word of period greater than D avoids every nonzero cyclic step. The cyclic lift argument below gives equality on this range. It fails at 12. |
| DA-08 | 1 | reported | [Sparse extra steps](../../../lab/astra_multilag/README.md) | Preserve the stronger contextual bounds separately from the scalar relaxation. The replay of tight runs with step 27 alone gives 1559/5265 for steps 1–19 plus 27. It does not certify 16/55 by itself. |
| DA-09 | 1 | verified | [Doubling cutoffs](../../../docs/research/interrupted-audit/calc.json) | The checked ladder gives 32 exact ratios. Q(26) is 189/260 using 14/65 at cutoff 52. The calculation gives no limiting ratio. |
| DA-10 | 2 | proof-checked | [Sandwich and power laws](../../../grok-dossier/lean-ci/proofs/GrokThm55.lean) | The named Mathlib job checked sandwich_lower, thm5_3, beta_three_lower and thm5_5. Estimates appearing as hypotheses still need their stated inputs. |
| DA-11 | 5 | derived | [Triple escape](../../../grok-dossier/beta_ladder/ladder.json) | The cyclic maximum for periods at least 13 is 6/19 by the cutoff-13 upper bound and period-19 witness. The cutoff-12 value 56/177 is larger by 2/3363. |
| DA-12 | 1 | derived | [Cyclic tail](../../../lab/neon_plateau_replay/README.md) | For periods at least 20 the cutoff-19 bound gives at most 8/27. At even periods a half-period step is included even when the two ends coincide. |
| DA-13 | 1 | verified | [Cyclic cache](../../../mcode-lab/results/roth_caps_cache.json) | Of 59 entries, 52 are numeric. Periods 53, 55–59 and 177 are null. A null is neither zero nor a verified capacity. |
| DA-14 | 1 | verified | [Replacement witnesses](../../../mcode-lab/results/frontier_classification.json) | Checked all 256 current family words and both words of each of three recorded upgrades. The 1/2 to 10/19 change is row two of Table 3. Its surrounding prose calls it row three. |
| DA-15 | 2 | computer-assisted | [Four terms through 10](../../../grok-dossier/beta_ladder/k_ladder.json) | The upper check at 7 and all lower checks at 7–10 agree on 6/11. |
| DA-16 | 6 | computer-assisted | [Four terms through 21](../../../grok-dossier/beta_ladder/K_LADDER.md) | Reproduced 27/56, 33/70, 8/17 and 5/11 from upper searches at 11, 12, 14 and 17 and lower words through each endpoint. |
| DA-17 | 6 | computer-assisted | [Four-term cutoff 22](../../../lab/cutoff22-future/README.md) | Checked 811,806,470 visits in the deposited certificate, eight negative controls and the period-78 lower word. The resulting value is 16/39 with intercept 236. |
| DA-18 | 6 | computer-assisted | [Four-term cutoffs 23–26](../../../lab/cutoff23-26/README.md) | All four deposited certificates passed with maximum 166. The period-27 word attains 11/27. No assertion here extends this value to 27. |
| DA-19 | 3 | derived | [Earlier cutoff-22 bounds](../../../lab/cutoff22-future/README.md) | The exact value 16/39 is below all four superseded upper bounds 7/16, 13/31, 18/43 and 23/55. Preserve them as history. |
| DA-20 | 1 | proof-checked | [Four-term cyclic comparison](../../../docs/research/interrupted-audit/Escape.lean) | T-07 is answered for every nonzero cyclic step. The maximum over p greater than D is 8/17 at each D from 11 through 16. The three escaping examples first fail at steps 12, 14 and 14. A required failure at D+1 is false at 12. |
| DA-21 | 6 | computer-assisted | [Five-term plateau](../../../docs/research/interrupted-audit/calc.json) | The upper check at 7 gives maximum 96. The 16-site word of period 25 avoids all steps 1–24. Monotonicity gives 16/25 throughout. |
| DA-22 | 5 | computer-assisted | [Five-term cutoffs 25 and 26](../../../lab/cutoff5-25/README.md) | The new upper traversal reached depth 108 and maximum score 38 at slope 3/5. The period-27 lower word gives 5/9. The exact unrestricted-period optimum is still outside this check. |
| DA-23 | 4 | computer-assisted | [Short five- and six-term ladders](../../../neon4-dossier/lab/results/beta_exact_rust.jsonl) | Replayed the breakpoints and lower words through cutoff 6 for five terms and 4 for six terms. In particular the five-term cutoff-6 value is 11/17. |
| DA-24 | 1 | computer-assisted | [Six replications](../../../mcode-lab/results/extended_cutoffs.json) | Compared the six stored entries to the other ladders, checked their words and covered them by the recomputed upper bounds. |
| DA-25 | 2 | proof-checked | [A3 and the bridge](../../../grok-dossier/lean-ci/proofs/GrokFV142A3.lean) | The job checked both namespaces for exists_free_not_summable and variants_lower_of_erdos3. The earlier bridge gap is superseded in the tested sources. |
| DA-26 | 2 | proof-checked | [No power law for triples](../../../grok-dossier/lean-ci/proofs/GrokFV142Variants.lean) | GrokFV.three_noPowerLaw passed the dependency check. It excludes the specified pure powers and leaves other asymptotic forms possible. |
| DA-27 | 3 | proof-checked | [Roth identification](../../../docs/research/HistoricalFindings.lean) | HistoricalFindings.maxCard_three_eq_rothNumberNat passed the dependency check, with its interval and cardinality conventions. |
| DA-28 | 2 | proof-checked | [Adjacent ratios in Lean](../../../grok-dossier/lean-ci/proofs/GrokCor59.lean) | cor5_9_pointwise and fixed_index_4096_from_estimates passed. A varying witness at each N and a fixed index under supplied estimates have different quantifiers. |
| DA-29 | 2 | reported | [Other formal reductions](../../../lean/BlockTransfer.lean) | Keep the finite transfer statements with their computational premises. The named audit sampled declarations and gives no blanket verdict on all cutoff modules. |
| DA-30 | 1 | reported | [Six-kernel campaign](../../../neon4-dossier/tsotchke-bridge/results/neon4_six_kernel_audit.txt) | Retain the original receipt at its source scope. A later single-toolchain dependency report cannot reproduce six distinct checker runs. |
| DA-31 | 9 | reported | [Fixed adjacent index](../../../lab/adjacent_windows/README.md) | Later work strengthens the density statement for a fixed adjacent pair. Do not specify the actual index or replace an upper-density conclusion by eventual decay. |
| DA-32 | 6 | verified | [Finite SAT](../../../grok-dossier/lab/verified_sat/replay-2026-12-01/cases.tsv) | All 312 distinct expected cases have both recorded successful verdicts and positive LRAT lengths. This checks the receipt inventory. The earlier run regenerated the traces. |
| DA-33 | 9 | verified | [Full second lift](../../../lab/sa2_exact_limit/README.md) | Later work reports a limiting value of 6/13 for the full hierarchy. Replayed the exact local identities and negative controls. This does not transfer the claim to the weaker U in the old challenge. |
| DA-34 | 7 | computer-assisted | [Full first lift](../../../lab/astra_sa_blocks/check.py) | Reproduced 15 primal and dual pairs for N=3–17, including 60/13 at 8 and 166/29 at 10. The block proof supplies the extension beyond these cases. |
| DA-35 | 6 | reported | [Positive semidefinite lift](../../../lab/astra_psd_onset/README.md) | Separate the first strict semidefinite gap at 15 from the order-two moment bound. Neither is a count of progression-free sets. |
| DA-36 | 1 | derived | [Lift indexing](../../../lab/astra_sa_blocks/README.md) | Match by multipliers and polynomial degree. In particular, the full one-round program includes multipliers outside the edge. The 4N/7 checks refer to that program. |
| DA-37 | 1 | reported | [Independent language checks](../../../grok-dossier/tsotchke-lab/README.md) | Retain the Eshkol and Rosette evidence by input and language. The exact-arithmetic replays here were in Python. |
| DA-38 | 7 | verified | [Top coefficients](../../../papers/suite/data/lc_table.json) | Regraded 44 supplied integer triples. Failures in this table occur at 58, 59, 63, 64, 65, 74 and 104. The independent full coefficient census stops at 40. Missing rows cannot be classified from this table. |
| DA-39 | 2 | reported | [Positional games](../../../lab/maker_breaker_k4/README.md) | Keep game thresholds indexed by player order, board and winning hypergraph. The interval count check gives no strategy certificate. |
| DA-40 | 1 | computer-assisted | [Maximal spectra](../../../lab/tsotchke_fit/maximal_spectrum.tsv) | One new enumeration matched all 169 nonzero counts through 40 and checked interval support at every length. Inclusion-maximal sets can have different sizes. |
| DA-41 | 4 | reported | [Saturation](../../../seats/astra-saturation4.md) | Keep the universal counting argument separate from finite four-term certificates and from attribution of the three-term result. |
| DA-42 | 2 | computer-assisted | [Two sparse steps](../../../lab/sparse_formal/one_three_density.md) | Six-bit dynamic programming agrees through length 500 with ceiling of 4n/7 except f(5)=4. The linked formal argument covers arbitrary length. |
| DA-43 | 5 | verified | [Short intervals](../../../seats/astra-short-intervals.md) | Tested the middle-site parity rule at 2k−1 and two-hole feasibility at 2k through k=100. Two disjoint step-one intervals force two holes at 2k. |
| DA-44 | 6 | reported | [Groups of order 64](../../../lab/astra_heisenberg/README.md) | Keep the group law and distinct-term convention with each table. The cyclic computations do not check the noncommutative case. |
| DA-45 | 1 | reported | [Reflected midpoint](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_lab-other.md) | The reflected midpoint table uses a different operation and distinct terms. No inference about ordinary interval progressions follows. |
| DA-46 | 2 | reported | [Other small censuses](../../../lab/astra_entropy_tail/README.md) | The independent census checks ordinary size counts through 40. Complement statistics, models and readouts require their separate observables. |
| DA-47 | 2 | computer-assisted | [Walk comparison](../../../lab/comb042_replay/README.md) | The incoming walk and half-interval census agreed on all 20 supports and 100 exact values. The ranking is tied to the stated walk and time. |
| DA-48 | 1 | computer-assisted | [43 sites](../../../lab/witness211/README.md) | The archived coordinates passed 11,025 interval triples and 12,341 occupied triples at length 211. This certifies a lower bound. |
| DA-49 | 3 | reported | [Dimension rounding](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_registers-bounds-atlas.md) | Keep the rounding estimate at the construction level. An estimate on a chosen dimension cannot rule out oscillations in the extremal function. |
| DA-50 | 2 | computer-assisted | [Sphere crossover](../../../neon4-dossier/CLAIMS.md) | Integer convolution gives 9,194,279,765 at squared radius 617 for d=11 and m=14, exceeding 2^33 at 27^11. Minimality over every parameter is outside this calculation. |
| DA-51 | 2 | reported | [Ternary counting](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_registers-bounds-atlas.md) | Limit points of the digit construction concern its counting function. They do not determine limit points for the extremal function. |
| DA-52 | 1 | reported | [Block constants](../../../BOUND_ZOO.csv) | Retain the dated comparison at construction level. The pair of constants does not establish a current record. |
| DA-53 | 1 | verified | [Sanders attribution](../../../BOUND_ZOO.csv) | Theorem 1.1 prints exponent five. Bloom explicitly identifies the calculation error and gives exponent six for that method. Preserve B006 and B006R with separate roles. |
| DA-54 | 2 | verified | [Bloom and Sisask](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_registers-bounds-atlas.md) | The note itself discusses 5/41. It is not independent evidence of an earlier announcement. Journal status remains unchecked here. |
| DA-55 | 1 | reported | [Finite prior art](../../../papers/suite/tools/check_cyclic_scope.py) | Keep finite published tables and the present replay separate. A computed extension alone cannot settle worldwide priority. |
| DA-56 | 1 | verified | [Register rows](../../../BOUND_ZOO.csv) | Each of B014N, B032R, B035R and B037R through B040R occurs exactly once. This checks identity, not all seven underlying references. |
| DA-57 | 1 | reported | [Identifier collision](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_registers-findings.md) | Treat the hexagon tag as a local label. Do not construct an arXiv citation from the numeric substring or infer historical reachability from a current link. |
| DA-58 | 1 | reported | [External claim dump](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_grok-seat-tsotchke-google.md) | Retain the proposed error and attribution counts as reader classifications. They do not constitute independent adjudication of 235 claims. |
| DA-59 | 1 | verified | [Cross-audits](../../../lab/neon_plateau_replay/README.md) | Recomputed the 19,925,242 edge inequalities and 702 cyclic tests. The 312 SAT verdicts were audited as receipts. Historical model-definition objections remain tied to their original versions. |
| DA-60 | 1 | reported | [Disjoint packing](../../../seats/astra-disjoint-packing.md) | The fixed k and fixed multiplicity result concerns a ratio of two extremal functions. It gives no absolute asymptotic formula for either. |
| DA-61 | 2 | reported | [Diagonal limits](../../../seats/astra-diagonal-limits.md) | The two orders of limits and separately chosen schedules of growing progression lengths cannot be interchanged with the fixed-length target. |
| DA-62 | 1 | verified | [MCode verifier](../../../mcode-lab/probe/mcode_verify.py) | Read its six output records and tested those values via the independent prefix code. The original command-line interface was not exercised. |
| DA-63 | 1 | reported | [Third-party ideas](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_mcode-opus.md) | Preserve MC14–MC22 and MCC04–MCC12 as documentary evaluations. No new provenance is inferred. |
| DA-64 | 1 | reported | [Transcription](../../../mcode-lab/notes/pollard_codex_transcription.md) | The transcribed theorem still needs a comparison against the exact cited version before promotion to a checked proof. |
| DA-65 | 1 | reported | [Windows dependency](../../../research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/X2_mcode-opus.md) | The AINTLIB path issue belongs to the historical checkout. The current Mathlib job does not test this different dependency. |
| DA-66 | 1 | reported | [Transcript variants](../../../neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md) | Preserve the 25-object study with its corrections. The sampled checks here do not constitute a full rerun of those objects. |

## Reproduction

The input tree is [d145b156](https://github.com/0thernes/erdos-142-atlas/tree/d145b156e6e38ba3ff8643511d0bb1bb25742fce). The all-period theorem was added at [3d84b66a](https://github.com/0thernes/erdos-142-atlas/commit/3d84b66a678c2cabe984d8d3dd3ed3d53c7589d5). Use a Git checkout with these objects, Python 3.12 and a GCC-compatible C++17 compiler supporting unsigned 128-bit integers. Run from the repository root.

~~~text
python -B docs/research/interrupted-audit/review_check.py --full
python -B docs/research/interrupted-audit/crosscheck_escape.py
~~~

The first command validates the 66 rows against the original proposal mapping and compares the entire new finite calculation with the saved JSON. Omit the final flag for a quick coverage check. The second checks the diagnostic counts and the three printed witness encodings. The Lean commands are in [Escape.txt](Escape.txt).

For the additional recorded runs use the input tree and the following commands. The two compiler commands put the executables in a scratch directory. The last one reads the decompressed certificate. On Windows the recorded C++20 run used static linking. PowerShell users can decompress the archive with Python's lzma module to avoid shell redirection of binary data.

~~~sh
python -B lab/neon_plateau_replay/replay.py
python -B lab/astra_step27/replay.py --check
python -B lab/astra_cyclic27/strict_prefix.py
python -B lab/astra_cyclic27/orbits.py
python -B lab/cutoff22-future/replay.py
python -B lab/cutoff23-26/verify.py --all-cutoffs
python -B lab/astra_sa_blocks/check.py
python -B lab/comb042_replay/crosscheck.py
python -B lab/witness211/verify.py
scratch=$(mktemp -d)
cp lab/sa2_exact_limit/verify_sa2_exact_limit.py "$scratch/"
python -B "$scratch/verify_sa2_exact_limit.py"
g++ -std=c++17 -O3 lab/astra_prefix_crosscheck/check.cpp -o "$scratch/check"
"$scratch/check" 39 3 13 16000000 35000000
g++ -std=c++20 -O3 -pthread lab/cutoff52-64/verify_cutoff52.cpp -o "$scratch/verify"
xz -dc lab/cutoff52-64/cert_k3_d52_14_65.ap3.xz > "$scratch/cert.ap3"
"$scratch/verify" "$scratch/cert.ap3" 2
~~~

The [original recovery](README.md) also covers the 195 historical conflicts, 123 search-log entries and separate design and SAT backlogs. These counts describe archival coverage. No blanket verdict is assigned to those items here.
