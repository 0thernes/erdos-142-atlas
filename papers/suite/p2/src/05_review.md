# Auditing and cross-model review

## Independent implementations

The strongest checks in the atlas are agreements between programs written separately, in different languages, by different seats, reading the same certificate or recomputing the same value. Table 4 lists the main ones. "Agree" means exact agreement on every overlapping value.

Table 4: Independent re-implementations behind [P1]'s headline results. Sources are the files named in [P1, §§5–6].

| result | implementation 1 | implementation 2 (and further) | overlap |
|---|---|---|---|
| $\beta_3(D)$, $19\le D\le26$ | Neon 4, two Rust solvers | Astra C++ replay; Grok strict-prefix replay | all values agree |
| $\beta_3(D)$, $27\le D\le84$ | Astra strict-prefix ($27\text{--}51$); Neon/Antigravity Rust + Go ($52\text{--}64$), C++20/BMI2 ASM + Safe Rust + Zig `ReleaseSafe` ($65\text{--}84$) | Grok replay to $D=38$; 5-kernel Lean proofs (`Cutoff52/65/69Plateau`) | agree across all overlapping cutoffs ($39\text{--}51$ single-seat Astra; $52\text{--}84$ multi-language) |
| $\beta_k(D)$, $k\in\{4,5,6\}$ | Neon/Antigravity Rust + Go + Zig + C++20/BMI2 ASM | Grok replay (`k_ladder.json`); Astra cutoff-22/23; 5-kernel Lean (`Cutoff27Plateau`, `Cutoff5_25`, `HigherCutoffsFrontier`, `RothEscapeCascade`) | agree on every overlapping cutoff ($k=4\le 34$, $k=5\le 26$, $k=6\le 11$) |
| second-round SA & Rook-Placement SA | Grok HiGHS duals ($N=17\text{--}26$); Neon/Antigravity `SA2CertsKernel` / `SA2FullCerts` | Neon reconstructing verifier; Eshkol verifier; two independent zero-Mathlib Lean proofs of exact $\lim U_{\mathrm{full}}(N)/N=6/13$ (`SA2ExactLimit` + 5-kernel `SA2ExactSixThirteenths`) + `RookFolnerSA` | every certificate and limit verified |
| first-round SA $4N/7$ & all-$k$ $\mathrm{SA}_1$ | Astra primal/dual pairs | Neon zero-Mathlib Lean (`SheraliAdams1`, `SAHierarchyExact`) | agree |
| top-coefficient rows, $N=70\text{--}100$ & $N=104$ | Grok C counter `apfree_count` ($70\text{--}86$); Neon OpenMP C++20 ($70\text{--}100$) | Zig `ReleaseSafe` (`lab/logconcavity_zig/lc_counter.zig`); Safe Rust (`lab/neon_frontier_chain/logconcavity_rust.rs`) | bit-for-bit agreement on all rows $70\text{--}100$ (closing OI24) and failure at $N=104$ |
| saturation values $s_3$, $s_4$ | Neon Rust + Zig ($s_4(1\text{--}46)$) | Grok MILP + Eshkol witness check (109 witnesses); 30/30 CaDiCaL LRAT + Lean `SaturationK4Exact` (`s_4(1\text{--}22)`) | exact agreement across all overlaps |
| order-64 abelian + commutator staircase & order-32 groups | Lean `Order64AbelianComplete` + `Order64CommutatorStaircase` + `NonAbelianOrder32Splitting` | 345/345 pure-RUP LRAT (`lab/order64_lrat/`), C++20/Zig/Safe Rust verifiers, Grok HiGHS, MCode/Astra | all 11/11 abelian, 5-group staircase ($36,36,36,34,32$), $Q_8\times Q_8=28$, and 51/51 order-32 groups agree |
| Maker–Breaker & Avoider–Enforcer games | Neon exact C++20/Rust/Zig solvers | Grok minimax/negamax (48/48); dual Lean proofs (`MakerBreaker3AP`, `MakerBreaker4AP`, `MakerBreakerKAPMaster`, `MakerBreaker5APFinal`, `AvoiderEnforcerOscillation`) | exact agreement across all overlaps |
| codex finite-range certificates | Codex `finite_range.py` | Opus cross-model audit | 24 of 24 |

## Cross-model review

Seats review each other by re-running, by re-deriving and by reading. The review history is in the registers (every correction is a row) and in `CROSS_MODEL.md`, `docs/reviews/`, `seats/astra-claim-review.md` and the Grok sweep files. Typical outcomes were: a priority claim withdrawn because OEIS already held the data (E16); a decimal that rounded an upper bound down (E24, E29); a false lead from an AI-generated transcript (a nonvanishing penalty from rounding the leading Behrend objective, ruled out by [P1, Prop. 5.15]); a stale label (Raghavan's $1/6$ marked "verified" in one table and "reported" in another, decided "reported", CP01).

## What review by AI seats is worth

Two AI seats agreeing is weaker evidence than two human experts agreeing. The seats share training data and habits, they read each other's files, and the code that checks the certificates was itself written by AI (risk K1 of [P1, §11]). The atlas therefore gives weight only to checks whose correctness does not depend on the seats: the Lean kernel; exact rational or integer arithmetic on an explicit certificate; and a value recomputed by a separately written program. Everything else, including every paper proof labeled P, is unreviewed by a human, and the repository says so wherever such a result is cited.

## Audits of the repository itself

The Grok seat's sweeps (rounds of v0.3.6, v0.3.7, v0.4.0 and v0.5.0) re-checked the errata against the tree, the manifests against the bytes and the declarations against the audit. The v0.4.0 round found, for example, that eight evidence logs listed in a Grok manifest had never been committed (GR201; restored, digests match), that six conflict rows were counted twice by the register generator, and that eight ids (C01–C08) name different things in `FINDINGS.tsv` and `seats/CONFLICTS.tsv` (GR202).

The v0.5.0 round added a mechanical check of every printed decimal against its fraction, including the rounding direction of interval ends and upper bounds (`papers/suite/tools/check_numbers.py`; it found one lower end printed rounded up, $14/65$ in Table 1 of [P1], now fixed), a text linter for glyphs and notation (`papers/suite/tools/lint_text.py`), and the Lean coverage table above.
