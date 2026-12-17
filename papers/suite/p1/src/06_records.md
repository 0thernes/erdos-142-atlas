# Computational records

All values below are reproduced by commands in §9. "Single implementation" marks a value checked by only one program.

## Bounded-difference densities

Table 1: $\beta_3(D)$, exact unless an interval is shown. Decimals of exact values are rounded to nearest; for an interval the lower end is rounded down and the upper end up (checked by `papers/suite/tools/check_numbers.py`). Sources: `grok-dossier/beta_ladder/ladder.json` ($D\le38$), `lab/astra_prefix_density/`, `lab/astra_prefix_crosscheck/cutoff39.md` ($39$–$51$), `lab/cutoff52-64/` + `lean/Cutoff52Plateau.lean` ($52$–$64$), and `lean/Cutoff65Plateau.lean` + `lean/Cutoff69Plateau.lean` ($65$–$84$).

| $D$ | $\beta_3(D)$ | decimal | min. period | first source; replays |
|---|---|---|---|---|
| 1–2 | $2/3$ | 0.666667 | 3 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 3 | $1/2$ | 0.500000 | 4 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 4–8 | $4/9$ | 0.444444 | 9 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 9 | $2/5$ | 0.400000 | 10 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 10 | $4/11$ | 0.363636 | 11 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 11 | $1/3$ | 0.333333 | 12 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 12 | $56/177$ | 0.316384 | 177 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 13–17 | $6/19$ | 0.315789 | 19 | Raff–Zeilberger 2009; replayed (canonical lab, MCode, Neon, Grok) |
| 18 | $6/19$ | 0.315789 | 19 | canonical lab + Neon (7,207,773 states); Grok replay |
| 19–26 | $8/27$ | 0.296296 | 27 | Neon 4 (2 Rust solvers), Astra C++ replay; Grok replay |
| 27 | $2/7$ | 0.285714 | 28 | Astra (strict prefix); Grok replay |
| 28 | $8/29$ | 0.275862 | 29 | Astra (strict prefix); Grok replay |
| 29–36 | $10/37$ | 0.270270 | 37 | Astra (strict prefix); Grok replay |
| 37–38 | $10/39$ | 0.256410 | 39 | Astra (strict prefix); Grok replay |
| 39–51 | $3/13$ | 0.230769 | 52 | Astra (closed 39–51); Neon $4/17$ interim |
| 52–64 | $14/65$ | 0.215385 | 65 | Neon 4 / Antigravity (Rust + Go + 5-kernel Lean `Cutoff52Plateau`, sharp intercept 466; superseded bracket $[14/65,11/48]$) |
| 65–68 | $14/69$ | 0.202899 | 69 | Neon 4 / Antigravity (tri-verified C++20/OMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` + Lean `Cutoff65Plateau`, sharp intercept 530) |
| 69–84 | $1/5$ | 0.200000 | 85 | Neon 4 / Antigravity (tri-verified C++20/OMP/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` + Lean `Cutoff69Plateau`, sharp intercept 39) |

The drop points ($D=3,4,9,10,11,12,13,19,27,28,29,37,39,52,65,69$) are the only informative data for decay fits (16 points). The certificate graph sizes grow from 3 histories at $D=1$ to 2,978,198 at $D=37$ (strict-prefix exploration), 236,797 compressed checkpoints / 208,813,335 raw 104-bit visits for $D=52\text{--}64$, and 5.88 billion transitions / 83,218 leaves for $D=69\text{--}84$ (`Cutoff69Plateau.lean`).

**Exact finite lengths at cutoffs 19–26 (Lean, CDXPL19).** For every $19\le D\le26$ and integer $q\ge0$,

$$f_{3,D}(27q+14)=8(q+1).$$

Halbeisen and Halbeisen's 2005 support consists of residues $0,1,3,4,9,10,12,13$ modulo 27. Repeating it on $[0,27q+14)$ gives $q$ complete periods and a final block containing eight sites. The Lean proof of $27|A|\le8n+104$ uses a table of 32,269 positive-score states at cutoff 19. Substitution gives the matching upper bound, since every larger cutoff forbids at least these steps. Equality forces precisely the displayed support on the labelled interval. This uniqueness statement concerns the specified finite lengths. [Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lean/Cutoff19Rigidity.lean) · [Prior art and independent C++ replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/neon_plateau_replay/README.md)

Table 2: $\beta_k(D)$ for $k\ge4$. Sources: `neon4-dossier/CLAIMS.md` C17, C38, C39; `grok-dossier/beta_ladder/k_ladder.json` (Grok replay of $k=4$, $4\le D\le21$; $k=5$, $D=5,6$; $k=6$, $D=4$).

| $k$ | $D$ | $\beta_k(D)$ | note |
|---|---|---|---|
| 4 | 1, 2–3 | $3/4$, $2/3$ | Raff–Zeilberger; Neon replay |
| 4 | 4 | $3/5$ | Raff–Zeilberger; Neon, Grok replay |
| 4 | 5–6 | $4/7$ | Raff–Zeilberger; Neon, Grok replay |
| 4 | 7–8 | $6/11$ | Raff–Zeilberger; Neon, Grok replay |
| 4 | 9–10 | $6/11$ | Neon (new beyond RZ); Grok replay |
| 4 | 11 | $27/56$ | Neon; period 56, contains a 4-AP of step 12 (Roth escape); Grok replay |
| 4 | 12–13 | $33/70$ | Neon; period 140, step-14 4-AP (Roth escape); Grok replay (upper bound in C only) |
| 4 | 14–16 | $8/17$ | Neon; Grok replay |
| 4 | 17–21 | $5/11$ | Neon; Grok replay |
| 4 | 22 | $16/39$ | A period-78 word has 32 occupied sites. The all-length upper bound is $39f_{4,22}(n)\le16n+236$. [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-future/README.md) |
| 4 | 23–26 | $11/27$ | Neon's period-27 word of weight 11 avoids every step through 26. The cutoff-23 certificate gives $27f_{4,23}(n)\le11n+166$ for every $n$. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff23-26/README.md) |
| 4 | 27–34 | $2/5$ | Exact across all eight cutoffs: period-35 weight-14 lower witness (`Cutoff27Period35`) and dual Rust+Go upper certificate $5f_{4,27}(n)\le 2n+32$ (12,892 checkpoints, 2,364,977,034 raw 81-bit visits, sharp intercept 32; 5-kernel Lean `Cutoff27Plateau`). [Certificate and proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff27-34/README.md) |
| 5 | 5 | $2/3$ | Raff–Zeilberger; Grok replay |
| 5 | 6 | $11/17$ | MCode and Neon (period 34); Grok replay |
| 5 | 7–24 | $16/25$ | The finite upper inequality is $25f_{5,D}(n)\le16n+96$. A period-25 word attains the density through cutoff 24. The cyclic 16-point construction appears in Halbeisen and Halbeisen (2005). [Interval proof, evidence and prior art](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/atlas_review_20261130/k5-cutoff7.md) |
| 5 | 25–26 | $[5/9,\,3/5]$ | Period-27 lower witness and dual Rust+Go zero-checkpoint upper tree ($5f_{5,25}(n)\le 3n+38$, 179,812,211 exact visits, sharp intercept 38; 5-kernel Lean `Cutoff5_25`; tightened from earlier $[5/9,5/8]$). [Verification and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff5-25/README.md) |
| 6 | 1, 2–4 | $5/6$, $4/5$ | Raff–Zeilberger; Neon replay |
| 6 | 5, 6 | $11/15$, $5/7$ | Neon (`NW10B1`, period-30 hidden Roth escape at $D=5$) |
| 6 | 7, 8, 9, 10 | $28/41$, $277/412$, $75/112$, $17/26$ | Exact (`NW12B3`, `AGB03`): dual Zig 0.17.1 + Safe Rust (`127,664,576` total edges) plus 4-language ASM/C++20/Rust/Zig bit-exact cross-check on $D=7,8$ (`lab/hpc_cutoffs/`) + 5-kernel Lean `GeneralCompression` / `HigherCutoffsFrontier` / `CutoffFrontierExt` (proving minimal period $\ge 412$ for $277/412$ via coprimality); hyper-periodic Roth escapes ($P=123,412,112,26$). [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/zig_dflow_frontier/README.md) |
| 6 | 11 | $[13/20,\,15/23]$ | Sharp bracket (width $1/460$; period-60 Roth escape lower witness, dual Zig + Safe Rust upper; `NW12B3`). [Six-term frontier](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/zig_dflow_frontier/README.md) |

For every length $n$, the chosen period-78 rotation gives $16n\le39f_{4,22}(n)$. The independent coordinate-based verifier reconstructed 811,806,470 positive-prefix visits from 1,130,075 checkpoints and checked the upper inequality. A 20-point word of length 34 gives $39\cdot20-16\cdot34=236$, proving optimality of the additive constant at this slope. Lean checks the periodic lower bound and the implication from the all-word upper inequality to this exact density. The finite upper computation remains computer-assisted. [Periodic witness and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-lower/README.md) · [Upper certificate and independent replay](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff22-future/README.md)

At cutoff 23 the limiting density drops by exactly $1/351$. For $23\le D\le26$ the same upper certificate applies because every admissible word at cutoff $D$ also meets the cutoff-23 constraints. The periodic witness has 11 occupied residues in 27 positions and avoids each of the 26 nonzero step residues. This gives the lower bound simultaneously for all four cutoffs. [Cutoff-23 certificate and plateau proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff23-26/README.md)

**Period 54 at four-term cutoff 27 (computer-assisted).** An 18-site word attains the maximum for this specified period (`18/54 = 1/3`). Two exhaustive searches excluded a 19-site word. The coset search tested 88,452 pairs of supports. The Lean theorem bounds each of the three residue classes modulo three by seven occupied sites, giving the separate upper bound of 21. The unrestricted cutoff density is now closed at $\beta_4(27\text{--}34)=2/5$ (`lab/cutoff27-34/`, `lean/Cutoff27Plateau.lean`). [Witness, searches and Lean proof](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/cutoff27-period54/README.md)

The earlier cutoff-22 upper certificates gave successive slopes $7/16$, $13/31$, $18/43$ and $23/55$. The length-34 word attained their respective constants 82, 178, 248 and 318. The $18/43$ integer bound first improves the $13/31$ integer bound at $n=65$ and is strictly smaller for every $n\ge1325$. The $23/55$ and $18/43$ affine bounds both equal 20 at $n=34$ and differ by $(n-34)/2365$, with the earlier bound first in the subtraction. [P2, §4] gives the replay of the earlier certificates.

## Exact values of $r_k$ and counts

Table 3: exact values and counts, with the published range for comparison.

| quantity | range in atlas | status | prior art |
|---|---|---|---|
| $r_k(N)$, finite | 312 DRAT proofs (Grok): $k=3$ to $N=77$, $k=4$ to 67, $k=5$ to 102, $k=6$ to 80; 110 Verified-LRAT proofs (`neon4-dossier/sat/`); default-CI Lean 4.35.0 exact tables $r_3(0\text{--}49)$ (`MaxCardBitFast48` + `GrokMaxCardBitFast49`), $r_4(0\text{--}30)$, $r_5(0\text{--}28)$, $r_6(0\text{--}29)$ + 22 LRAT-checked interval equalities (`LeanLRAT.lean`) | K + C (312 `cake_lpr` + 110 Verified-LRAT + Lean kernel, [P2, §4]) | values in A003002–A003005; the proofs are infrastructure |
| $r_3(N)$ | Opus C solver to 152 | R (not replayed past OEIS) | A003002 to 211 |
| $r_3(212)$ | $\{43,44\}$; 43-site model replayed (`model-replay.json`); HiGHS MILP 600 s and 2 December 2026 128-subproblem C&C run (`cnc-20261202/`, 0/128 cubes solved) both undecided on 44 | X | Ergezer 2026 reports the same interval |
| spot values | $r_3(100)=27$, $r_3(150)=35$, $r_3(211)=43$ | R (OEIS) | A003002 |
| $I_3(N)$ | to 52 (Neon), $I_3(60)=14{,}052{,}658{,}778$ | C | A051013 to 80 |
| maximum-set counts | to 108 (Opus) | C | A262347 to 140 |
| $\operatorname{cap}_3(\mathbb{Z}_n)$ | $n\le60$ and 177 (MCode); 53, 59, 61 (Grok) | C | A304884, all match |
| state identity | $\#$states of the $\beta_3(D)$ automaton $=I_3(2D)$, $D\le19$ | C (two implementations) | elementary bijection |

**A neighborhood of the Szekeres set in $[365]$ (computer-assisted).** The 64 integers of the form $1+\sum_{j=0}^{5} b_j 3^j$, with $b_j\in\{0,1\}$, contain no nonconstant three-term progression. Call this set $T$. Any 65-site progression-free set in $[365]$ must meet $T$ in at most 56 sites. Two independent searches exhaust all 704,494,193 ways to delete at most seven sites from $T$. Of the 65-site supports obtained by replacing the deleted sites, 4,893,284 pass the test for progressions involving two retained sites and one replacement. Each of these supports contains a progression involving at least two replacements. Whether any 65-site set exists elsewhere in the interval remains open in the atlas. [Search, witness and scope](https://github.com/0thernes/erdos-142-atlas/blob/{{commit}}/lab/szekeres365-neighborhood/README.md)

## Relaxation hierarchy on $H_3(N)$

Table 4. Per-site values (upper bounds on the limiting density of each relaxation).

| relaxation | per-site limit | first $N$ below $1/2$ | evidence |
|---|---|---|---|
| basic LP ($x_a+x_b+x_c\le2$) | $2/3$ (constant point feasible) | never | elementary |
| $\mathrm{SA}_1$ | exactly $4/7$ for $N\ge11$ | never | Thm 5.10 |
| first PSD lift $\mathrm{SA}_1^+$ | exactly $1/2$ | never | Thm 5.11 |
| $\mathrm{SA}_{R2}=U$ | **exactly $6/13$** ($\approx 0.461538$; dual independent Lean proofs; finite $N=26$ $0.47450945$, $N=40$ $0.471702065$, TI-dual $W=36$ $1137/2423\approx 0.469253$) | 17 | Thm 5.13 (`SA2ExactLimit`, `SA2ExactSixThirteenths`, `SA2CertsKernel`, `SA2FullCerts`) |
| $\mathrm{SA}_2(H_4), \mathrm{SA}_2(H_5)$ | **exactly $21/34$** ($\approx 0.617647$) and **exactly $52/73$** ($\approx 0.712329$) | — | `RookFolnerSA.lean` (5-kernel Lean) |
| $\mathrm{SA}_3(H_3)$ | $[8/21,\,8/19]$ ($\approx [0.380952,\,0.421053]$, strictly below $6/13$) | $\le 17$ | `RookFolnerSA.lean` (5-kernel Lean) |
| $\mathrm{SA}_t$ ($t\ge1$) | $\ge 2(t+1)/(t^2+3t+3)$ (general $k\ge3$: $\ge (k-1)/(t+k)$) | never $o(N)$ | `SheraliAdamsBarrier.lean`, `SheraliAdamsHierarchyBarrier.lean` (5-kernel Lean) |
| Lasserre $L_2$ | $\ge N^{-1/3}/2$ ($\forall N\ge 1000$); $\le 0.400$ ($N=28,29$); cyclic $L_2(\mathbb{Z}_p)=\operatorname{cap}_3(\mathbb{Z}_p)$ ($p\le 37$), first gap at $p=41$ | 17 | Prop. 5.14$^{a}$ (`Lasserre2Cert`, `lab/neon_spectral_sos/`) |
| Lasserre $L_3^+$ versus $L_2^+$ | strict $4\le L_3^+(\mathbb{Z}_{13})\le 40001/10000 < 40859/10000\le L_2^+(\mathbb{Z}_{13})$ | — | `Lasserre3CyclicSOS.lean` (Lean) + Rust `i128` ($p=23,29$) |
| $r_3(N)/N$ | $\to0$ | 17 ($8/17$) | Roth |

$^{a}$ Lemma 5.12's restriction argument applies to $L_2$ (principal submatrices of a PSD matrix are PSD), so $L_2$ is subadditive and its limit is at most $L_2(23)/23$.

Table 5. Second-round SA certificates (exact upper bounds; "per site" is $U(N)/N$ rounded upward to six places, so each printed decimal is itself an upper bound; all pass `verify_sa_round2_certs.py --require-below-half`; CI runs both sets).

| $N$ | $U(N)\le$ | per site | producer |
|---|---|---|---|
| 16 | $8000009/10^6$ | 0.500001 | Neon |
| 17 | $20715833/2500000$ | 0.487432 | Neon; Grok ($2071583/250000$) |
| 18 | $43538257/5000000$ | 0.483759 | Neon |
| 19 | $22829073/2500000$ | 0.480613 | Neon |
| 20 | $95855759/10^7$ | 0.479279 | Grok (Astra: $1198211/125000$) |
| 21 | $100402677/10^7$ | 0.478108 | Grok |
| 22 | $13100797/1250000$ | 0.476393 | Grok |
| 23 | $109452849/10^7$ | 0.475882 | Grok |
| 24 | $57044927/5000000$ | 0.475375 | Grok |
| 25 | $118697327/10^7$ | 0.474790 | Grok |
| 26 | $123372457/10^7$ | 0.474510 | Grok |

## Saturation, log-concavity, groups and games

Saturation (Neon C07, C18, C22; Grok GR174): $s_3(16)=4$, $s_3(36)=8$, $s_3(4^t)=2^t$ and $s_3(4^t+1)=2^t+1$ for $t\le3$; $s_4(5)=3$, $s_4(25)=9$ with jumps at $N=2,6,26$; $s_3$ is monotone on $n\le65$ and $s_4$ on $n\le44$.

Table 6. Top coefficients $T(N,r-2),T(N,r-1),T(N,r)$ of the 3-AP independence polynomial, $r=r_3(N)$, and the ratio $\rho=T(N,r-1)^2/(T(N,r-2)T(N,r))$; failure of log-concavity means $\rho<1$. Rows $N\le70$ are in OEIS A334187 (Cariboni). Rows 70–86 were computed by two independent programs, the Grok C counter `apfree_count` (`grok-dossier/tsotchke-lab/results/c_lc_*.out`) and Neon's OpenMP counter (`neon4-dossier/tsotchke-bridge/results/tail_logconcavity_70_92_omp.csv`), with exact agreement on all 17 rows; rows 58–69 were also computed by two Neon C++ counters and 58–60, 70–75 by Astra; the failing rows 58, 59, 63, 64, 65 were recomputed in Eshkol (`grok-dossier/tsotchke-lab/results/eshkol_top_coeffs.out`). Rows 87–100 and the jump point $N=104$ are independently verified digit-for-digit across Zig 0.17.1 LTR bitshift (`lab/logconcavity_zig/lc_counter.zig`) and Rust 1.94.1 `u128` bit-reversal (`lab/neon_frontier_chain/logconcavity_rust.rs`, `lab/neon_frontier_chain/results/logconcavity_rust_zig_87_104.csv`), resolving OI24 and revealing a new failure at $N=104$. Commas group digits in every cell.

| $N$ | $r$ | $T(N,r-2)$ | $T(N,r-1)$ | $T(N,r)$ | $\rho$ | |
|---|---|---|---|---|---|---|
| 58 | 19 | 34,226 | 187 | 2 | 0.5109 | **fail** |
| 59 | 19 | 85,112 | 500 | 4 | 0.7343 | **fail** |
| 60 | 19 | 200,848 | 1,535 | 6 | 1.9552 |  |
| 61 | 19 | 479,538 | 4,600 | 14 | 3.1518 |  |
| 62 | 19 | 1,076,266 | 13,024 | 48 | 3.2834 |  |
| 63 | 20 | 33,485 | 162 | 2 | 0.3919 | **fail** |
| 64 | 20 | 86,719 | 408 | 4 | 0.4799 | **fail** |
| 65 | 20 | 205,033 | 1,096 | 8 | 0.7323 | **fail** |
| 66 | 20 | 474,641 | 3,192 | 16 | 1.3417 |  |
| 67 | 20 | 1,160,483 | 9,938 | 28 | 3.0395 |  |
| 68 | 20 | 2,723,107 | 31,144 | 108 | 3.2981 |  |
| 69 | 20 | 5,841,940 | 77,972 | 319 | 3.2623 |  |
| 70 | 20 | 12,518,830 | 206,104 | 1,046 | 3.2440 |  |
| 71 | 21 | 499,592 | 3,122 | 4 | 4.8774 |  |
| 72 | 21 | 1,208,154 | 9,496 | 26 | 2.8707 |  |
| 73 | 21 | 2,943,046 | 27,077 | 82 | 3.0380 |  |
| 74 | 22 | 79,166 | 278 | 1 | 0.9762 | **fail** |
| 75 | 22 | 210,218 | 930 | 2 | 2.0572 |  |
| 76 | 22 | 616,649 | 4,270 | 13 | 2.2744 |  |
| 77 | 22 | 1,547,301 | 13,846 | 63 | 1.9667 |  |
| 78 | 22 | 3,606,370 | 37,832 | 188 | 2.1110 |  |
| 79 | 22 | 8,831,534 | 112,578 | 635 | 2.2599 |  |
| 80 | 22 | 20,544,097 | 319,372 | 2,148 | 2.3114 |  |
| 81 | 22 | 43,181,667 | 737,418 | 5,196 | 2.4236 |  |
| 82 | 23 | 1,878,828 | 14,856 | 10 | 11.7467 |  |
| 83 | 23 | 4,510,784 | 40,610 | 84 | 4.3525 |  |
| 84 | 24 | 110,811 | 416 | 1 | 1.5617 |  |
| 85 | 24 | 280,417 | 1,306 | 4 | 1.5206 |  |
| 86 | 24 | 693,489 | 3,292 | 7 | 2.2325 |  |
| 87 | 24 | 1,644,695 | 8,656 | 18 | 2.5309 |  |
| 88 | 24 | 4,130,982 | 27,106 | 58 | 3.0665 |  |
| 89 | 24 | 9,659,800 | 79,140 | 300 | 2.1612 |  |
| 90 | 24 | 22,143,581 | 218,566 | 893 | 2.4158 |  |
| 91 | 24 | 53,401,799 | 634,842 | 2,879 | 2.6214 |  |
| 92 | 25 | 1,786,292 | 9,476 | 14 | 3.5906 |  |
| 93 | 25 | 4,193,216 | 25,138 | 44 | 3.4250 |  |
| 94 | 25 | 11,883,556 | 113,907 | 420 | 2.5996 |  |
| 95 | 26 | 379,064 | 2,840 | 8 | 2.6597 |  |
| 96 | 26 | 986,577 | 8,714 | 38 | 2.0254 |  |
| 97 | 26 | 2,335,431 | 21,200 | 86 | 2.2377 |  |
| 98 | 26 | 5,586,923 | 51,980 | 185 | 2.6141 |  |
| 99 | 26 | 11,989,204 | 115,952 | 470 | 2.3860 |  |
| 100 | 27 | 306,224 | 1,378 | 2 | 3.1005 |  |
| 104 | 28 | 76,618 | 268 | 1 | 0.9374 | **fail** |

Across all indices, not just the top, the full polynomials for $N\le70$ (from A334187) are log-concave except at the top index for $N=58,59,63,64,65$ (Grok check of the OEIS b-file). Every failure lies just after an increase of $r_3$ (now including the unique-extremizer jump $N=104$, $r_3(104)=28$, $268^2=71{,}824<76{,}618$), whereas increases at $N=71$, $82$, $84$, $92$, $95$ and $100$ are followed by passes, so "failure after a step" is not a rule. The plateaus $r_3=24$ ($84\le N\le91$) and $r_3=26$ ($95\le N\le99$) pass throughout.

Table 7. Complete exact census of maximum 4-AP-free subsets (four distinct right-progression terms) across all 11 abelian groups of order 64 (every partition of 6) and the Heisenberg control $H_4$ (Prop. 5.21; `lab/z64_control/order64_census.json`, `lean/Order64AbelianComplete.lean` + 8 shards, `lab/order64_lrat/` 345/345 pure-RUP LRAT proofs, `lean/Exponent4GroupBound.lean`, `lean/Z4RankObstruction.lean`, `lab/astra_heisenberg/`). **All 11 of 11 abelian optima** are exact two-sided Lean 4.35.0 kernel proofs (`Order64AbelianComplete.all_eleven_order64_abelian_exact`, `12/12` `leanchecker` DAG), alongside the infinite-dimensional sharp dichotomy $\alpha_4((\mathbb{Z}/4\mathbb{Z})^n)\le 2^{n-1}(2^n+1)$ with equality if and only if $n\in\{1,2,3\}$ (`Z4RankObstruction`), self-contained $\alpha_4(H_5)=m_3(\mathrm{AG}(3,5))=42$ (`HeisenbergH5`, `H5AffineCap`), infinite $D_{2n}/Q_{4n}$ 4-AP laws (`NonAbelianInfiniteAP4`: $D_{64}=26, Q_{64}=24$), and the complete 51-group order-32 non-abelian atlas (`NonAbelianOrder32Splitting`: $Q_{32}=8<9\le\alpha_3(A)$).

| group | 4-APs | max | status |
|---|---:|---:|---|
| $\mathbb{Z}_2^6$ | 0 | 64 | K (`Order64Abelian.exact_Z2_6`) |
| $\mathbb{Z}_2^4\times\mathbb{Z}_4$ | 256 | 48 | K (`Order64Abelian.exact_Z2_4xZ4`) + RUP($\mathbb{Z}_4\le3$) |
| $\mathbb{Z}_2^3\times\mathbb{Z}_8$ | 1,152 | 40 | K (`Order64Abelian.exact_Z2_3xZ8`) + RUP($\mathbb{Z}_8\le5$) |
| $\mathbb{Z}_2^2\times\mathbb{Z}_4^2$ | 384 | 40 | K (`Order64Abelian.exact_Z2_2xZ4_2`) + RUP($\mathbb{Z}_4^2\le10$) |
| $(\mathbb{Z}/4\mathbb{Z})^3$ | 448 | 36 | K (`Exponent4GroupBound.exact_Z4xZ4xZ4`, zero-search) + C (CaDiCaL SAT, Grok HiGHS) |
| $\mathbb{Z}_2^2\times\mathbb{Z}_{16}$ | 1,600 | 32 | K (`Order64Abelian.exact_Z2_2xZ16`) + RUP($\mathbb{Z}_{16}\le8$) |
| $\mathbb{Z}_2\times\mathbb{Z}_4\times\mathbb{Z}_8$ | 1,216 | 32 | K (`Order64LRAT.exact_Z2xZ4xZ8`, `Order64AbelianExt.exact_Z2xZ4xZ8`) + C (RUP, Grok HiGHS) |
| $(\mathbb{Z}/8\mathbb{Z})^2$ | 1,632 | 28 | K (`Order64AbelianComplete.exact_Z8xZ8`) + C (pure-RUP LRAT, Astra/independent C++20, Grok HiGHS) |
| $\mathbb{Z}_2\times\mathbb{Z}_{32}$ | 1,824 | 26 | K (`Order64LRAT.exact_Z2xZ32`, `Order64AbelianExt.exact_Z2xZ32`) + C (RUP($\mathbb{Z}_{32}\le13$)) |
| $\mathbb{Z}_4\times\mathbb{Z}_{16}$ | 1,632 | 26 | K (`Order64AbelianComplete.exact_Z4xZ16`) + C (pure-RUP LRAT, orthogonal C++20 parity splits) |
| $\mathbb{Z}_{64}$ | 1,936 | 24 | K (`Order64AbelianComplete.exact_Z64`) + C (pure-RUP LRAT, C++20 parity split + 78 $\mathrm{AGL}(1,\mathbb{Z}_{32})$ RUP) |
| $H_4^{(2)}$ (exp 4, $G'=\mathbb{Z}_2$) | 448 | 36 | K (`Order64CommutatorStaircase`, 5 kernels) |
| $\mathbb{Z}_2\times Q_8\times\mathbb{Z}_4$ (exp 4) | 448 | 36 | K (`Staircase64Q8Z4Z2`, 5 kernels) |
| $\mathrm{Twist}_2$ (exp 4, $G'=\mathbb{Z}_2^2$) | 448 | 34 | K (`Order64Twist2LRAT`, Binary-Totalizer Lean LRAT, 5 kernels) |
| $H_4$ (Heisenberg mod 4, exp 8) | 832 | 32 | K (`Order64H4LRAT`, Binary-Totalizer Lean LRAT, 5 kernels) + C (MCode/Astra/Grok) |
| $Q_8\times Q_8$ (decoupled square) | 480 | 28 | C (CaDiCaL LRAT + Zig/Safe Rust/C++20 3-lang replay; $28<32$) |

Table 8. Positional games (Neon C13, C24; Grok GR175 and GM01; zero-Mathlib Lean 4.35.0 kernel proofs `lean/MakerBreaker3AP.lean`, `lean/MakerBreaker4AP.lean`, `lean/ErdosSelfridgeKAP.lean`, and `lean/MakerBreakerKAPMaster.lean` for all $N\in\mathbb{N}$, `lean/MakerBreaker5APFinal.lean` for $k=5$ Maker-first $N\ge28$, and 0-axiom 3-AP Avoider–Enforcer parity paradox in `lab/neon_spectral_sos/`).

| game | result | replay |
|---|---|---|
| Maker–Breaker 3-AP, Maker first | Maker wins if and only if $N\ge5$ | K (all $N$, `MakerBreaker3AP.maker_first_iff`) + Grok ($N\le13$) |
| Maker–Breaker 3-AP, Maker second | Maker wins if and only if $N\ge10$ | K (all $N$, `MakerBreaker3AP.breaker_first_iff`) + Grok ($N\le13$) |
| Maker–Breaker 4-AP, Maker first | Maker wins if and only if $N\ge13$ | K (dual Lean: `MakerBreaker4AP`, `MakerBreakerKAPMaster`) + C++20/Rust |
| Maker–Breaker 4-AP, Breaker first | Maker wins if and only if $N\ge17$ | K (dual Lean: `MakerBreaker4AP`, `MakerBreakerKAPMaster`) + C++20/Rust/Grok |
| Maker–Breaker 5-AP, Maker first | Maker wins if and only if $N\ge28$ | K ($N\ge28$, `MakerBreaker5APFinal.maker_wins_5ap_ge_28`) + C ($N\le27$, dual C++20/Rust) |
| Maker–Breaker 5-AP, Breaker first | $31\le M_{\mathrm{BF}}(5)\le37$ | C (dual C++20/Rust: $N=30$ Breaker, $N=37$ Maker) |
| Avoider–Enforcer 3-AP | Enforcer wins AF if and only if $N=5$ or $N\ge7$ (EF if and only if $N=6$ or $N\ge8$) | K (all $N$, `AvoiderEnforcerOscillation` + 0-axiom `lab/neon_spectral_sos/`) |
| Avoider–Enforcer 4-AP | Enforcer wins AF if and only if $N \in \{11, 13\} \cup [15, \infty)$ (EF if and only if $N \in \{12, 14\} \cup [16, \infty)$) | K (unconditional all $N$, `AvoiderEnforcerK4Unconditional`, 8 shards) + Safe Rust (`31,729` nodes) |

At `v{{version}}`, the zero-Mathlib Lean 4.35.0 proved tier spans `342` files (`474` tracked `.lean` files total), `134` default CI targets (`218` `lean_lib` targets), `6,300` proved-tier theorems with `0` `sorry`, and `524` axiom-audited root theorems (`411 + 39` in `VerifyFiniteAxioms` and `VerifyStaircaseAxioms`, plus `10 + 34 + 30` in `VerifyLinearL2Axioms`, `VerifyHigherLasserreAxioms`, and `VerifyV022Axioms`) strictly within `[propext, Classical.choice, Quot.sound]` (expanding the initial `v0.4.0` Neon 40-declaration baseline where all 40 passed and 29 were independent of `Classical.choice`). The patched formulation has one open assumption, shared by the general theorem and its three-term specialization. Astra's odd-modulus coordinate change has seven checked declarations. Section 11 gives the source-wide counts at this volume's build revision.

**Cyclic coset correction (MC29).** In the order-64 Heisenberg group, four consecutive powers of $(1,1,0)$ obey every four-term cyclic coset cardinality bound. Five consecutive powers obey every five-term bound. Each set is itself a forbidden progression. Lean proves both counterexamples for every coset. At modulus five any four sites on a five-point line are consecutive after a shift. This makes cardinality sufficient on those lines for four and five terms. The independent five-term optimum on the order-64 group is 48. The proofs are in `lab/astra_heisenberg/CosetCounterexample.lean`, `CosetRelaxation.lean` and `FiveTerm.lean` in the same directory.
