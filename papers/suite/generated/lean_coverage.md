Rows: 40 (one row groups the 29 non-mathematical errata). Before v0.5.0: proved 3, partial 6, statement 1, open 18, not formalizable now 8, not formalizable 2. Now (after v0.5.0 and rounds 5–6): proved 8, decide 7, partial 13, statement 2, not formalizable now 8, not formalizable 2.

| id | statement | Lean status | where | note |
|---|---|---|---|---|
| L5.1 | Lemma 5.1, existence of $\beta_k(D)$ (subadditivity, Fekete) | proved | `grok-dossier/lean-ci/proofs/GrokStatements.lean: GrokStmt.f_subadditive, GrokStmt.tendsto_beta, GrokStmt.beta_le_div` | Mathlib; CI job grok-lean-ci |
| L5.2 | Lemma 5.2, strict-prefix reduction | partial | `lab/atlas_review_20261130/StrictPrefix28.lean: strictBound_to_all (D = 28 instance); lab/atlas_review_20261130/FiveTermCutoffs.lean (k = 5, D = 7)` | general $k,D$ not stated in Lean |
| T5.3 | Theorem 5.3, the sandwich bounds for $\beta_3(D)$ in terms of $r_3$ | proved | `GrokStmt.thm5_3 (both halves: GrokStmt.sandwich_lower, GrokStmt.sandwich_upper)` | lower half by the periodic block construction; axioms propext, Classical.choice, Quot.sound |
| T5.4 | Theorem 5.4, finite certificate inequality $q\,f_{k,D}(n)\le pn+M$ | partial | `GrokStmt.Stmt_Cert (statement); StrictPrefix28.cutoff28_interval and FiveTermCutoffs.cutoff7_interval (instances, conditional on the enumeration)` | certificates themselves checked by C++ verifiers, not in Lean |
| T5.5 | Theorem 5.5, no power law: $\log(1/\beta_3(D))=o(\log D)$ | proved | `GrokStmt.thm5_5 (from GrokStmt.beta_three_lower, GrokStmt.beta_three_le_one, GrokStmt.sandwich_lower, behrend_maxCard_three)` | The limit is proved. The Behrend estimate gives the upper bound on $\log(1/\beta_3(D))$ with $C=4$. P1 proves the growing lower bound on paper. |
| T5.6 | Theorem 5.6, certified ladder of $\beta_3(D)$ | partial | `GrokFinite.beta3_52_lower and beta3_52_bracket (decide); lean/FiniteFrontier.lean: period28_free_27, period52_free_51 (decide, witnesses at D = 27 and 51); CyclicDensity.word19_free (beta3(19) witness); StrictPrefix28 (D=28)` | most rungs are checked by independent C++/Rust verifiers only |
| P5.7 | Proposition 5.7, the D=12 Roth escape | partial | `GrokFinite.roth_escape_margin (decide; arithmetic margin)` | beta3(12) itself rests on the certificate verifier |
| P5.8 | Proposition 5.8, $r_3/r_m\to0$ for $m\ge65$ under Raghavan's bound | statement | `GrokStmt.Stmt_Prop5_8 (hypothesis FV142V.RaghavanBound)` | depends on an unrefereed analytic bound; proof needs real-analysis estimates not yet written |
| C5.9 | Corollary 5.9, pointwise minimum, fixed-index liminf and upper-density estimate | proved | `GrokStmt.cor5_9_pointwise, GrokStmt.cor5_9_of_prop5_8, GrokStmt.fixed_index_4096_from_estimates` | The pointwise bound allows a varying index. The $j\le64$ liminf uses Prop. 5.8. Published analytic estimates, supplied as Lean hypotheses, give a fixed $j\le4096$ and upper density at least $1/4094$. |
| T5.10 | Theorem 5.10, first-round Sherali–Adams value $4N/7$ | partial | `neon4-dossier/lean/Neon4Erdos142/SoSBarrier.lean: sa2_full_four_sevenths_barrier (feasible point, lower bound)` | the matching dual (upper) certificate is checked in exact rationals by Python, not Lean |
| T5.11 | Theorem 5.11, first PSD separation | not formalizable now | – | the separating value comes from a floating-point SDP solve; no exact PSD certificate exists to check |
| L5.12 | Lemma 5.12, subadditivity of $U$ | partial | `GrokU.U, GrokU.feasible, GrokU.U_one, GrokU.U_three, GrokU.Stmt_Lemma5_12, GrokChallenges.Lemma5_12` | Round 6: U(N) is defined as the SA_R2 degree-3 moment LP on {0..N-1}. U(1)≤1 and U(3)≤2 are proved (standard axioms only). Subadditivity and $r_3(N)\le U(N)$ are recorded as GrokU.Stmt_U_subadditive and Stmt_r3_le_U, not as unproved theorems. |
| T5.13 | Theorem 5.13, $U(N)<N/2$ for $N\ge17$; limit $\le123372457/260000000$ | partial | `GrokFinite.sa2_26 (decide; arithmetic of the bound)` | dual certificates (exact rationals) checked by Python verifiers; a Lean checker needs an LP-value definition of U(N) (see L5.12), not written |
| P5.14 | Proposition 5.14, order-two Lasserre | not formalizable now | – | numerical SDP equality; no rational certificate |
| P5.15 | Proposition 5.15, the integer-dimension ripple is not real | not formalizable now | – | statement about floating-point solver output |
| P5.16 | Proposition 5.16, opposite regime $N\le2k$ | partial | `grok-dossier/lean-core/GrokFinite.lean: prop516_* (decide, every instance with k ≤ 5); lean/FiniteFrontier.lean: r_4_7, r_5_9 (decide)` | general $k$ by paper proof only |
| T5.17 | Theorem 5.17, saturation numbers $s_3$, $s_4$ | partial | `neon4-dossier/lean/Neon4Erdos142/Saturation.lean, Base4Saturation.lean, Base5Saturation4.lean, ExactWitnesses.lean` | combinatorial constructions proved; asymptotic packaging not |
| T5.18 | Theorem 5.18, library bridge (`APFree` and `IsAPOfLength`) | proved | `neon4-dossier/lean/Neon4Erdos142/FormalAudit.lean: oai_eq_fc_of_ge_two` | core Lean, five kernels (Neon C32) |
| P5.19 | Proposition 5.19, the unconstrained statement is a tautology | proved | `FormalAudit.tautology_exploit_unconstrained_asymptotic` |  |
| P5.20 | Proposition 5.20, false comment in the patched statement | proved | `neon4-dossier/lean/Neon4Erdos142/PatchedGrammarRefutation.lean: nat_log2_truncation_not_harmless_for_relOne` |  |
| P5.21 | Proposition 5.21, Heisenberg versus abelian, order 64 | not formalizable now | – | exhaustive search over subsets of a 64-element group; kernel check needs a compact certificate format (none yet) |
| P5.22 | Proposition 5.22, Maker–Breaker 3-AP game | not formalizable now | – | game-tree search output; same obstacle as 5.21 |
| E12 | erratum E12, the integer $27^{11}$ | decide | `GrokFinite.erratum_E12` |  |
| E19 | erratum E19, $r_4(7)=5$ refutes the OP01 formula | decide | `GrokFinite.erratum_E19` |  |
| E24 | erratum E24, rounding direction of 109452849/230000000 | decide | `GrokFinite.erratum_E24` |  |
| E29 | erratum E29, rounding direction of 22829073/47500000 | decide | `GrokFinite.erratum_E29` |  |
| E13 | erratum E13, twin sets allow $A=B$ | not formalizable now | – | definitional wording in prose; nothing to check beyond the corrected definition |
| E14 | erratum E14, 11 values listed for 17 values of $N$ | not formalizable | – | bookkeeping error in a table |
| E21 | erratum E21, $s_3(N)\le4\sqrt N$ | partial | `see T5.17` | the corrected bound is part of Thm 5.17 |
| E07 | erratum E07, ripple refuted | not formalizable now | – | see P5.15 |
| E10 | erratum E10, the EHPS constant | not formalizable now | – | real constant from an analytic optimisation |
| EPROV | errata E01-E06, E08, E09, E11, E15-E18, E20, E22, E23, E25-E28, E30-E32 and P-1, P-3-P-6 (24 + 5 rows) | not formalizable | – | priority, citation, licence, provenance or process statements, not mathematics |
| P-2 | paper erratum P-2, upper-bound decimals rounded down | decide | `GrokFinite.erratum_P2` | the five printed per-site bounds are ≥ the certified fractions; every printed bound is also re-checked by papers/suite/tools/check_numbers.py |
| P-7 | paper erratum P-7, limit bound from $N=26$ | decide | `GrokFinite.sa2_26` |  |
| B3.22L | $\beta_4(22)\ge16/39$ (32 sites in period 78) | decide | `Period78.modular, Period78.admissible, Period78.prefix_lower, Period78.lower` | Kernel arithmetic checks all 1,716 start and step pairs. Periodic lifting and the all-length prefix lower bound are proved. |
| B3.22U | $\beta_4(22)=16/39$ and $39f_{4,22}(n)\le16n+236$ | partial | `Cutoff22Block.cutoff22_affine_of_blocks, Period78.exact_of_upper, Period78.intercept_sharp` | C++ checkpoint enumeration and independent coordinate replay establish the all-word upper inequality. Lean proves the conditional density and sharpness. |
| B3.23L | $\beta_4(26)\ge11/27$ (11 sites in period 27) | proved | `Cutoff23Plateau.modular, Cutoff23Plateau.admissible, Cutoff23Plateau.prefix_lower, Cutoff23Plateau.cutoff27_prefix_iff` | The kernel checks 702 pairs of residues and steps. Every prefix avoids the cutoff-26 patterns and has at least the stated lower density. The first step-27 violation occurs at length 82. |
| B3.23U | $\beta_4(D)=11/27$ for $23\le D\le26$ | partial | `Cutoff23Plateau.affine, Cutoff23Plateau.exact_of_upper, Cutoff23Plateau.intercept_sharp, Cutoff23Plateau.drop_from_cutoff22` | A C++ coordinate checker supplies the cutoff-23 upper inequality. Lean verifies the conditional density, sharp additive constant 166 and drop of 1/351. |
| RKFIN | finite values of $r_k(N)$ | partial | `GrokFinite r3_1 … r3_12, r4_1 … r4_11, r5_1 … r5_11 (decide); larger N by cake_lpr-verified UNSAT proofs (312/312)` | cake_lpr is HOL4-verified but outside Lean; the CNF encoder is trusted |
| FC142 | Erdős #142 itself (patched statement) | statement | `lean/ (patched statement; depends on sorryAx)` | the open problem |

Table: Lean coverage of P1's numbered statements and errata (`grok-dossier/lean-coverage/COVERAGE.md`).
