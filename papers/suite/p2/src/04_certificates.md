# Certificates and how to check them

## Formats

* **Periodic witnesses** (lower bounds for $\beta_k(D)$): a word of period $p$, checked for legality and density by any program.
* **Potential and strict-prefix certificates** (upper bounds for $\beta_k(D)$): a finite set of histories with maximal score $M_D$ for a rational target $p/q$; [P1, Lemma 5.2] (after Raff–Zeilberger [@raffzeilberger2009] for small $D$) turns them into $\beta_3(D)\le p/q$ and [P1, Thm 5.4] into $r_3(n)\le\lfloor(pn+M_D)/q\rfloor$.
* **Rational LP duals** (Sherali–Adams values [@sheraliadams1990]): an exact rational dual vector whose objective bounds the relaxation; the verifier rebuilds the constraint matrix itself and checks feasibility and objective in rational arithmetic, with no floating point.
  For the second linear round, Lean proves the definition-level facts used by the paper: subadditivity, the two base bounds and the embedding of any extremal 3-AP-free set as a feasible integral point. The full statement is `GrokU.lemma5_12` [P1, Lemma 5.12]. The numerical dual certificates have their own exact rational replay.
* **SDP rationalisations** (Lasserre [@lasserre2001] and PSD bounds): a rational matrix whose positive semidefiniteness is checked exactly (Cholesky in rationals); the solver run that produced it is not bit-for-bit reproducible, the check is.
* **DRAT/DRUP proofs** (finite $r_k$ values): checked by `drat-trim` and, since v0.5.0, by the verified chain DRUP → LRAT (`drat-trim -L`) → `cake_lpr` (CakeML, verified in HOL4): 312 of 312 `s VERIFIED UNSAT` (GR206, `grok-dossier/lab/verified_sat/`). For a subset of the finite interval, Lean proves the equivalence between the progression clauses and progression avoidance for every $k\ge 2$. Lean also checks the G2 counter's two directions for every valid threshold. Given those ordered clauses, the replay assigns variable numbers and recovers all 312 archived DIMACS hashes. The general correctness of numbering and serialization remains open ([P1, §11]). The logical prefix-counter encoding in the separate $r_3(212)$ search has its own Lean equivalence ([P1, §4]).
* **Lean proofs**: checked by the Lean 4 kernel, with axiom lists printed and a tamper test that must fail.

**December 1 replay (computer-assisted).** The verifier regenerated all 312 finite-interval formulas and proofs and checked them with `cake_lpr`. The DIMACS inputs, DRUP traces and LRAT proofs matched the archived digests. In a separate four-term calculation at cutoff 22, all 26 cyclic cases, one for each period from 23 to 48, also reproduced their archived LRAT digests and passed the checker. Each cyclic result excludes the weight threshold stated for its own period. [Finite interval receipts](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/grok-dossier/lab/verified_sat/replay-2026-12-01/README.md) · [Cyclic receipts](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/grok-dossier/certs/cyclic_k4_d22/independent-replay/README.md)

## Commands

Table 3: Verifier commands, run from the repository root. CI runs the Sherali–Adams, Lean, fence-audit, encoding and $\beta_3$-ladder checks on every push; the others were last run on the box on 30 November (US Pacific) or 1 December 2026 (Manila). "Expected" is what a correct checkout prints.

| claim in [P1] | command | expected |
|---|---|---|
| second-round SA certificates (Table 5) | `python -B neon4-dossier/lab/verify_sa_round2_certs.py --require-below-half grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N*.json` | `VERIFIED` for every file |
| $\beta_3$ ladder, $D\le38$ (Table 1) | `python -B grok-dossier/beta_ladder/verify.py` | agrees with `ladder.json` |
| $\beta_k$, $k\ge4$ (Table 2) | `python -B grok-dossier/beta_ladder/verify_k.py` | agrees with `k_ladder.json` |
| cutoffs 39–51 | `lab/astra_prefix_crosscheck/check.cpp`, `layers39.cpp` (README there) | `cutoff39.tsv`, `receipt.tsv` |
| finite $r_k$ proofs | `just verify` (Codex `finite_range.py verify`, `constraint_cores.py verify`) | pass |
| 312 SAT proofs | Astra's replay (`docs/research/SCIENTIFIC_REVIEW.md`); `python grok-dossier/lab/verified_sat/lrat_replay.py` | 312 hashes match; `drat-trim` accepts; `cake_lpr` prints `s VERIFIED UNSAT` 312 times |
| $\beta_4(22)=16/39$ (Table 2) | [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-future/README.md) | Lean checks admissibility of all prefixes of the period-78 word and their lower counts. An independent C++ reader reconstructed 811,806,470 visits from 1,130,075 checkpoints for the matching upper bound. A 34-site witness attains the additive constant 236. |
| Lean, kernel-checked finite facts | `bash grok-dossier/lean-core/run.sh` (required CI job `grok-lean-core.yml`) | 70 theorems; `TamperMustFail.lean` rejected |
| Lean coverage table | `python grok-dossier/lean-coverage/lean_coverage.py` | `LEANCOV_OK`; no dangling Lean reference |
| Lean, zero-Mathlib library | CI job `lean 4.35.0 kernel audit` (`neon4-dossier/lean`) | builds; axioms within the standard three; tamper test rejected |
| Lean, Mathlib drafts & proofs | `grok-dossier/lean-ci/run_all.sh` | 33 files in 5 dependency waves (incl. `GrokProp58`, `GrokProp516`, `GrokThm513`, `BehrendRounding`, `GrokProp515`, `GrokThm517`, `GrokSaturation`, `GrokConstants`, `GrokProp57`) compile; `TamperMustFail.lean` fails |
| Lean 4.35.0 zero-Mathlib kernel suite | `cd lean && lake build && lake env leanchecker MakerBreaker3AP Order64Abelian Order64AbelianExt LeanLRAT Order64LRAT Lasserre2Cert StrictPrefixReduction StrictPrefixCertEngine RothEscapeD12 RothEscapeD13 SheraliAdams1Certs PSDSeparation OppositeRegime MaxCardBitFast48 GrokMaxCardBitFast49 MaxCardHigherK LratSoundness RothEscape Cutoff52Plateau Cutoff27Plateau Cutoff5_25 HeisenbergH5 SheraliAdamsBarrier` | zero errors, zero `sorry`, zero `native_decide`, standard axioms only (`leanchecker` exit 0 across all default targets; 5-kernel verified on the v0.14.0 frontier modules) |
| `Triple52` ($\beta_3(52..64)=14/65$), `Four27` ($\beta_4(27..34)=2/5$), `Five25` ($\beta_5(25..26)\le 3/5$) | [Cutoff 52–64 replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff52-64/README.md) · [Cutoff 27–34 replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff27-34/README.md) · [Cutoff 5–25 replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff5-25/README.md) | Dual Rust + independent 16-goroutine Go + ISO C++20 verifiers agree visit-for-visit (`208,813,335` / `2,364,977,034` / `179,812,211` visits; sharp constants `466`, `32`, `38`; plus native Lean `ReplayBlocks27.lean` at $k=4, D=27$); 5-kernel Lean proves induction and witnesses |
| Heisenberg $H_5 \cong \mathrm{AG}(3,5)$ ($\alpha_4(H_5)=42$) | [Heisenberg $H_5$ proof and replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/heisenberg_h5/README.md) · [`lean/HeisenbergH5.lean`](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lean/HeisenbergH5.lean) | 5-kernel Lean proves odd-coordinate bijection, 42-cap, and 155-plane $+606>0$ double-counting; Rust 10-plane exhaustion (`128,978,013,388` nodes) + exact Rust/Go 11-plane agreement prove UNSAT at size 43 |
| $r_3(212)$ 128-cube cover (undecided farm) | [`grok-dossier/lab/r3_212/cnc-20261202/README.md`](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/grok-dossier/lab/r3_212/cnc-20261202/README.md) | `march_cu` 128-cube cover verified via `cake_lpr`; `0/128` cubes decided by deadline (`r_3(212) \in \{43,44\}` stays open) |
| stdlib CDCL + RUP/DRAT/LRAT & cross-verifier | `python -B lab/sat/certified_proofs.py --verify && python -B -m unittest discover -s lab/sat` | 23/23 receipts verified; all `test_sat_kit`, `test_rup_verifier`, `test_lrat_bridge`, and `test_cross_verifier` (differential `verify_rup.py` vs `drup.py`) tests pass |
| order-64 abelian census & $\mathbb Z_{64}=24$ | `python -B lab/z64_control/verify_order64_census.py --verify` | all 11 abelian groups + $H_4$ verified; 6 base RUP + 78 $\mathrm{AGL}(1,\mathbb Z_{32})$ RUP proofs accepted by `verify_rup.py` |
| fence audit | `python scripts/lean_sorry_fence_audit.py` | 0 violations |
| top-coefficient rows (Table 6), counter 1 | `grok-dossier/tsotchke-lab/c/lc_scan2.sh` | `results/c_lc_*.out` |
| top-coefficient rows, counter 2 | `neon4-dossier/tsotchke-bridge/tail_logconcavity_70_92_omp.cpp` | `neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv` |
| interval CNF encoding | `python lab/astra_audit/verify_grok_encoding.py` | the reconstructed CNF matches the Grok logs |
| register, errata, open issues | `python grok-dossier/tools/make_open_issues.py --check` | no stale file |

The cutoff-23 certificate uses 154,591 checkpoints. Coordinate-based replay visited 1,072,566,147 nodes and checked 187,904 block leaves. The largest score $27s-11n$ for admissible words of length $n$ and weight $s$ was 166. At cutoffs 24–26, admissibility implies cutoff-23 admissibility. The same upper bound and Neon's period-27 witness of weight 11 give the four exact densities. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff23-26/README.md) · [Lean statements](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lean/Cutoff23Plateau.lean)

The earlier $23/55$ upper certificate has its own replay record. Grok produced the dump. Neon’s enlarged-table checker and a native Lean executable each recovered 94,724,059 histories, 95,095,130 verified edges and maximum surplus 318. The latter checks the complete instance outside the kernel. Lean proves the symbolic induction from closure to the inequality for all admissible words. The sharper $16/39$ upper certificate uses a separate checkpoint file and verifier. [Earlier dump, hashes and replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-23-55/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-future/README.md)

## Lean coverage

Every numbered statement and every mathematical erratum of [P1] has a row below saying how much of it the Lean kernel checks. The table is generated and its Lean references are checked for existence on every build.

<!-- include: generated/lean_coverage.md -->

## How to check without trusting any seat

1. Re-run a verifier from Table 3 on a fresh clone; compare with "expected".
2. Recompute two or three values with a program you wrote yourself (Table 6 rows take seconds to minutes for $N\le86$; $\beta_3(D)$ for $D\le12$ takes seconds).
3. Read the certificate file directly: the Sherali–Adams duals are JSON lists of exact rationals.
4. Compare Appendix A with the Git blobs at its build commit. Compare tagged artifacts with the release manifest at the tag.
5. Read [P5] for every known residual error before relying on a number.
