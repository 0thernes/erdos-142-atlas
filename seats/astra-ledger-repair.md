# Classification repair for the findings ledger

The original 164-row ledger at commit `fc8e00c54a9a` used some zone names, proof descriptions and editorial judgments in its class column. The change below assigns each affected finding one of the ten [documented classes](../AGENTS.md). The existing zone, evidence and statement retain their original meaning. The dated classifications remain available here for comparison.

| Finding | Previous class | Revised class | Reason for the classification |
|---|---|---|---|
| B29 | derived | gap | The upper and lower endpoints of the defect-exponent window leave its limiting value unresolved. |
| D02 | weird | blindspot | Tracking optimal density alone misses the change from a 177-cycle to a 19-cycle. |
| D04 | insight | blindspot | Families with the same optimum can encode different sets of constraints. |
| D06 | derived | gap | The sandwich leaves a multiplicative interval between the two densities. |
| D07 | derived | gap | The comparison holds off an exceptional set whose cutoffs still require control. |
| D09 | weird | blindspot | The sequence of optimal densities can obscure the changes in period. |
| D10 | conjecture | problem | The proposed leading asymptotic for bounded differences is an explicit research problem. The evidence label remains conjecture. |
| D17 | insight | blindspot | The comparison exposes a dependence between the two rates that an independent fit could overlook. |
| M03 | weird | blindspot | The row identifies an underexplored geometric approach. |
| M04 | nonsense | error | The row identifies a specific incorrect density heuristic. |
| M10 | weird | blindspot | The row identifies an underexplored coding-theory approach. |
| M16 | weird | gap | The proposed comparison of quadratic and cubic level sets lacks a test. |
| M25 | weird | gap | The density for the identified greedy constructions remains undetermined. |
| M26 | derived | hole | The countermodel identifies an insufficiency in the proposed hypotheses. |
| M27 | derived | gap | The lower bound and the cited construction leave the sharp saturation scale unresolved. |
| M28 | derived | gap | The sharp ratio on a large set of scales leaves the all-scale question unresolved. |
| M29 | derived | issue | Four inequivalent meanings of the asymptotic target require explicit terminology. |
| M30 | derived | concern | The cost of changing scales can affect conclusions transferred between the two models. |
| C01 | creepy | blindspot | A finite plateau conceals variation across interval lengths. |
| C02 | creepy | concern | The difference between a finite density and the construction benchmark matters when extrapolating. |
| C10 | weird | gap | The row explicitly records an unknown density. |
| C24 | weird | blindspot | The extremal cardinality alone omits the multiplicity of its witnesses. |
| C26 | creepy | concern | Two subsequence limits challenge inference of a single normalization constant. |
| C27 | creepy | concern | The observed spread and local maxima affect interpretation of a fitted constant. |
| C28 | creepy | gap | Finite adjacent ratios leave their limiting behavior unresolved. |
| X06 | nonsense | concern | The entry groups public misconceptions without specifying a single erroneous proposition. |

The evidence label changed from `computed` to `computer-assisted` for **C02, C26, C27 and C28**. The four rows cite finite calculations. Every original status was already in the declared vocabulary, with 156 open and eight fixed.

## Verification

Two isolated directories received copies of the table generator. The first used the Git blob from `fc8e00c54a9a`; the second used the revised working copy. Each generator ran in its own directory. A TSV comparison keyed on unique finding ID found 164 common IDs, zero missing originals, 26 class differences and four evidence-label differences. Every other cell on the 164 rows matched, including wording, zones, next steps, sources and statuses.

The revised snapshot included the 15 separately added findings AS01–AS15. All 179 rows passed checks against the ten classes, nine evidence labels and five statuses. The resulting status counts were 157 open, ten fixed, eight accepted, three refuted and one unknown. The new rows are outside the 30-cell repair. The comparison tested metadata and preservation of text. Each mathematical claim retains its own evidence and verification status. [Table generator](../scripts/gen_tables.py) · [Ledger schema](../AGENTS.md)

## Bound registry corrections

| ID | Correction and evidence |
|---|---|
| B025–B027 | Replaced the legacy label *computed* with *computer-assisted* for the three finite adjacent-length ratios. |
| B028 | The product of the 62 adjacent ratios gives $r_3/r_{65}$. A subsequence and pigeonhole argument establishes that some fixed $3\le j\le64$ has $\liminf_{N\to\infty}r_j(N)/r_{j+1}(N)=0$. The older wording assigned a full limit to $r_3/r_4$. The argument leaves the value of $j$ unspecified. [Derivation](../FRONTIER.md) |
| B029 and B029H | Preserved B029 for Bloom and Sisask's three-term reciprocal-sum result. B029H records the higher-length consequence in OpenAI's upstream Lean comparator, with evidence label *reported*. The upstream comparison concerns the existence of a positive-step progression of every requested length. Its internal quantitative target is weaker than the manuscript's headline upper bound. B013 records that headline as *paper-only*, and B014 records the weaker input. The local audit checked the statement and did not rerun this Lean development. [Bloom and Sisask](https://arxiv.org/abs/2007.03528) · [Upstream comparator scope](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/docs/159.md) |
| B044 | Recorded $8/27$ as the maximum among words with a period at most 68. The period-27 example supplies the unrestricted lower bound. The recovered search log ends with a timeout, but its checkpoint contains completed decisions for every period from 1 through 68 inclusive. Each requested threshold is $\lfloor 8p/27\rfloor+1$, and all 68 results exclude it. A local Python 3.12 replay independently confirmed the maxima through period 40 and attainment at 27. [Checkpoint](../erdos142-opus-computation/cross_model_audit/results_period_check_D19.json) · [Search log](../erdos142-opus-computation/cross_model_audit/logs/period_check_D19.log) · [Period-40 verifier](../period19.py) |

At that replay the regenerated registries contained 179 findings and 55 bounds. The higher-length row was subsequently assigned B029H. The constant improvement, provisionally numbered B048 during the merge, is recorded in the current register under B050. All 24 lab tests passed, including a regression test for nonempty, unique IDs across the two registries, legal proof labels in both and legal classes and statuses in the findings. [Regression test](../lab/tests/test_registry_schema.py)

## Deduplication replay on November 30, 2026

The November 29 JSON audit recorded 34 claim-schema violations and five flagged bound rows. Four bound rows had invalid labels (B025, B026, B027 and B029). B028 incorrectly assigned a fixed numerator and denominator to the subsequence result. Neon's N14 records that earlier audit. The regression suite still feeds the original B028 statement to the validator and checks that it raises the mathematical flag. [Historical audit](../seats/neon-report.md) · [Regression test](../lab/tests/test_dedupe.py)

After regenerating the four canonical tables, the November 30 replay used 181 atlas findings and 59 bounds. The bound audit returned zero flags. All eight remaining class violations came from the original Fable/Opus seat report. FO05, FO06, FO07, FO09, FO21, FO25 and FO26 use `derived` as a class, and FO28 uses `speculation`. All 17 AS findings are attributed to Astra. The coverage table spans 20 zones and four seats. The cutoff-19 density is closed at $8/27$ through cutoff 26. The exact density at cutoff 27 remains open. [Opus report](../seats/opus-report.md) · [Coverage](../lab/out/coverage.csv) · [Cutoff certificate](../lab/neon_plateau_replay/README.md)

The engine retained all 220 claim records, the declared FO12/N05 disagreement and the unguarded two-node gauge cycle. FO12's displayed wording identifies two subsequential limits. That observation is compatible with the continuum asserted by N05. The graph preserves the contributors' dispute about whether the earlier pair exhausted the possibilities. The fixed-point counts were 213 in, five out, zero unknown and two marked as conflicting. The second pass reproduced the normalized graph. Two full runs produced byte-identical JSON and CSV. Their LF-normalized SHA-256 digests were `c79f6d7da1454bdd09f73842d7b4542c46a165a81107355aa2c9f3fb75cb4b8d` and `7344d70e1ffb496b93bf425295a63a00672849cc5948d5131e662d09f28550dc` respectively. All 25 lab tests passed under Python 3.9 and Python 3.12. [Generated audit](../lab/out/dedupe.json)
