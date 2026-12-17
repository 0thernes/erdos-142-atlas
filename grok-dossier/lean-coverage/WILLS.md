# Lean wills for formalizable items still short of a complete proof

Grok seat, round 7. This is the next concrete Lean move for every formalizable row of `missing_inventory.tsv` that is not already **proved** or **decide**. It does not replace `LEAN_WILLS.md` (generated from the registers).

| id | Lean status | Will |
|---|---|---|
| L5.2 | partial | state and prove the general k,D strict-prefix reduction, using the D=28 and k=5 D=7 instances as special cases. |
| T5.4 | partial | a Lean checker that a prefix certificate implies Stmt_Cert, discharging instances from committed receipts. |
| C5.4S | partial (implication proved; arithmetic checker landed) | Kernel checker in GrokCor54: E_211, lineCert_of_card_bound, lines_hold_on_claim, window_holds_on_claim, finiteStrict_of_claim. Table arithmetic is closed by decide (standard axioms only); CI check_r3_claim.py. |
| T5.6 | partial | most rungs are C++/Rust; some witnesses are decide |
| P5.7 | partial | margin arithmetic is decide |
| P5.8 | statement | prove GrokChallenges.Prop5_8 / GrokStmt.Stmt_Prop5_8 from the Raghavan hypotheses, or record the remaining analytic hypotheses explicitly. |
| T5.10 | partial | feasible point is proved; dual is Python |
| T5.11 | open | a Lean statement of the separation theorem and a checker for the rational certificates in lab/astra_psd_onset and lab/astra_psd_cut. |
| T5.13 | partial | depends on L5.12 and dual certificates |
| P5.15 | partial | Real identity, half-step bound and uniform epsilon estimate checked. |
| P5.16 | partial | instances k≤5 are decide |
| T5.17 | partial | combinatorial constructions proved |
| E21 | partial | see T5.17 |
| B3.22U | partial | upper enumeration in Lean |
| B3.23U | partial | upper checker in Lean |
| RKFIN | partial | a Lean checker for cake_lpr traces, or a kernel-checked encoding plus imported upper bounds. |
| FC142 | statement | a sorry-free intended formal-conjectures statement, then a proof or a precise obstruction. |
| CH_212 | statement (challenges file) | a cake_lpr (or equivalent) proof that r3(212) cannot be 44, or a 44-site witness; nothing is claimed until one exists. |
| CH_B427 | statement (challenges file) | a cutoff-27 prefix certificate meeting 11/27, or a periodic word beating 11/27; the equality is mathematically open. |
| LC_TOP | decide (arithmetic of claimed coefficients) | formalize the coefficient enumeration or import a maximum-set witness for each N. |
| BETA3_3_13 | partial overlap with T5.6; plateaus themselves not in Lean | Lean statements for each plateau interval and a kernel check of the periodic words; prefix exploration remains computer-assisted until a Lean checker exists. |

**Completed on 17 December 2026.** The former BETA3_8_27 task is covered by [Cutoff19Rigidity.density](../../lean/Cutoff19Rigidity.lean) at [99c27579](https://github.com/0thernes/erdos-142-atlas/commit/99c27579). Lean checks a strict-prefix certificate on 32,269 states. The [full C++ graph replay](../../lab/neon_plateau_replay/README.md) remains independent.
