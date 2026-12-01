# Auditing and cross-model review

## Independent implementations

The strongest checks in the atlas are agreements between programs written separately, in different languages, by different seats, reading the same certificate or recomputing the same value. Table 4 lists the main ones. "Agree" means exact agreement on every overlapping value.

Table 4: Independent re-implementations behind [P1]'s headline results. Sources are the files named in [P1, §§5–6].

| result | implementation 1 | implementation 2 (and further) | overlap |
|---|---|---|---|
| $\beta_3(D)$, $19\le D\le26$ | Neon 4, two Rust solvers | Astra C++ replay; Grok strict-prefix replay | all values agree |
| $\beta_3(D)$, $27\le D\le51$ | Astra strict-prefix programs | Grok replay to $D=38$ | agree to $D=38$; $39\le D\le51$ rest on Astra's programs alone (one seat) |
| $\beta_k(D)$, $k\ge4$ | Neon | Grok replay (`k_ladder.json`) | agree where both ran |
| second-round SA, $N=17$–$25$ | Grok HiGHS duals | Neon reconstructing verifier; Eshkol verifier | every certificate verified |
| first-round SA $4N/7$ | Astra primal/dual pairs | Neon Lean lower bound (K) | agree |
| top-coefficient rows, $N=70$–$86$ | Grok C counter `apfree_count` | Neon OpenMP counter | 17 of 17 rows agree, including the failure at $N=74$ |
| top-coefficient rows, $N=87$–$92$ | Neon OpenMP counter | none | single implementation (K5) |
| saturation values $s_3$, $s_4$ | Neon Rust | Grok MILP + Eshkol witness check | 109 witnesses re-checked |
| Maker–Breaker thresholds | Neon exact solver | Grok minimax and negamax | 48 of 48 values |
| codex finite-range certificates | Codex `finite_range.py` | Opus cross-model audit | 24 of 24 |

## Cross-model review

Seats review each other by re-running, by re-deriving and by reading. The review history is in the registers (every correction is a row) and in `CROSS_MODEL.md`, `docs/reviews/`, `seats/astra-claim-review.md` and the Grok sweep files. Typical outcomes were: a priority claim withdrawn because OEIS already held the data (E16); a decimal that rounded an upper bound down (E24, E29); a false lead from an AI-generated transcript (a nonvanishing penalty from rounding the leading Behrend objective, ruled out by [P1, Prop. 5.15]); a stale label (Raghavan's $1/6$ marked "verified" in one table and "reported" in another, decided "reported", CP01).

## What review by AI seats is worth

Two AI seats agreeing is weaker evidence than two human experts agreeing. The seats share training data and habits, they read each other's files, and the code that checks the certificates was itself written by AI (risk K1 of [P1, §11]). The atlas therefore gives weight only to checks whose correctness does not depend on the seats: the Lean kernel; exact rational or integer arithmetic on an explicit certificate; and a value recomputed by a separately written program. Everything else, including every paper proof labelled P, is unreviewed by a human, and the repository says so wherever such a result is cited.

## Audits of the repository itself

The Grok seat's sweeps (rounds of v0.3.6, v0.3.7, v0.4.0 and v0.5.0) re-checked the errata against the tree, the manifests against the bytes and the declarations against the audit. The v0.4.0 round found, for example, that eight evidence logs listed in a Grok manifest had never been committed (GR201; restored, digests match), that six conflict rows were counted twice by the register generator, and that eight ids (C01–C08) name different things in `FINDINGS.tsv` and `seats/CONFLICTS.tsv` (GR202).

The v0.5.0 round added a mechanical check of every printed decimal against its fraction, including the rounding direction of interval ends and upper bounds (`papers/suite/tools/check_numbers.py`; it found one lower end printed rounded up, $14/65$ in Table 1 of [P1], now fixed), a text linter for glyphs and notation (`papers/suite/tools/lint_text.py`), and the Lean coverage table above.
