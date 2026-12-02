# Fidelity audit — the Google AI dump vs the 2026-11-30 frontier

Every row is a claim from `Google AI Search Ideas.txt` (block/line), a verdict, and what the repo says. Classes: **correct**, **outdated**, **error**, **misleading**, **speculative**, **unverifiable**.

| # | Claim in the dump | Verdict | Repo / primary source |
|---|---|---|---|
| 1 | #142 asks for `f_k` with `r_k/f_k → 1`; $10,000; open | correct | erdosproblems.com/142; `ATLAS.md` §1 |
| 2 | "We do not even know the exact order of magnitude for any k ≥ 3" | **correct** (the Θ-level order is open; Grok E06/C4) | no Θ-order is known for any `k ≥ 3`; the coarse `N^{1-o(1)}` is not an order of magnitude, and the fine log-power is open. `ATLAS.md` §1.1; `BOUND_ZOO.csv` B042 |
| 3 | Best k=3 upper bound is `N exp(-c(log N)^{1/12})` (Kelley–Meka) | **outdated** | 1/12 → 1/9 (BS 2023) → 1/6 up to log-log (Raghavan 2026). `BOUND_ZOO` B001–B004 |
| 4 | "Raghavan improved the exponent toward 1/6" | correct shape, **weak** | Raghavan gives the `(log N/loglog N)^{1/6}` shape; the 1/6 exponent is the current frontier, not an aspiration. `ATLAS.md` §1.2 |
| 5 | k=4 lower bound `N exp(-c(log N)^{1/3})` (Rankin) | **error** | Rankin/O'Bryant exponent for k=4 is 1/⌈log₂4⌉ = **1/2**, not 1/3 (1/3 is the k=5..8 step). `ATLAS.md` §5.1 |
| 6 | Behrend constant `2√2≈2.828`, improved to ~2.667 (EHPS 2024) | correct but **superseded** | 555tery 2026: `2√ln(250/73)≈2.219010`, kernel-checked; `BOUND_ZOO` B050 |
| 7 | "No candidate formula exists; nobody has proposed one in print since Szekeres 1936" | correct as of the dump | our O-C1 is an explicit *candidate* (labelled ours); the dump's historical claim is from `erdosproblemaday.com/day/142-white-whale` |
| 8 | Lean existential loophole: `f := r` satisfies the formal statement | correct | `Opus142Vacuity.lean`; `FORMALIZATION.md` S01–S03, F01–F03 |
| 9 | To fix it, require `f` to be elementary (constants, N, +, ×, exp, log) | correct direction | Astra's `FormulaAudit` grammar; `lean/Erdos142Patched.lean` `Formula` grammar. The dump does not note the diagonalization theorem (no countable grammar captures every sequence) |
| 10 | Croot–Sisask almost-periodicity; Bohr dimension polylog | correct | `docs/methods.md`; `BOUND_ZOO` B003/B005 |
| 11 | KM iteration yields `exp(-c(log N)^{1/12})` | correct historical | superseded (row 3) |
| 12 | `r_3(100) = 30` (block 21 table) | **error** | `r_3(100)=27` (OEIS A003002; `opus-dossier/data/b003002.txt`) |
| 13 | "Nobody on Earth knows r_3(150)" (block 22) | **error** | `r_3(150)=35`; OEIS tabulates to 211; Opus solver exact to 152. The dump's own blocks 23/25 compute 26..42, so it contradicts itself |
| 14 | r_3(26..42) values (11,11,11,11,12,12,13,14,15,16,16) | correct (a selection) | full list: 11,11,11,11,12,12,13,13,13,13,14,14,14,14,15,16,16; OEIS A003002 b-file and `lab/out/results.json` agree |
| 15 | Cap set `F_3^n`: slice rank `2.756^n`, `|A| ≤ N^{0.921}` | correct for the finite field | Ellenberg–Gijswijt; `PORTALS.csv` cap sets |
| 16 | k≥4 needs higher-order obstructions; nilsequence tower | broadly correct | `ATLAS.md` §5; LSS 2024; `BOUND_ZOO` B012 |
| 17 | LSS: `r_k(N) ≤ N exp(-(loglog N)^{c_k})` | correct | `BOUND_ZOO` B012 (k≥5; the dump sometimes omits the k≥5 qualifier — see MC10) |
| 18 | "Integer-dimension ripple": `ψ(√log N)` oscillation from rounding the optimal dimension | **refuted** (GR97/98: rounding loss ≤ 0.102/√ln N → 0) | lead; matches T4/no-limit and the jleng01 question; not established. `HYPOTHESES.md` T4/Q1 |
| 19 | The optimal constant is an infinite-dimensional convex optimization over probability measures | **speculative but coherent** | new lead; the variational/measure-optimization lens; first experiment in `IDEAS.md` |
| 20 | Hardy-field `L`-functions (exp/log closure) as the formula class | correct framework | matches Astra's grammar; `FORMALIZATION.md` §8 |
| 21 | "ZFC independence / Gödelian uncomputability / Layer 17 Void" | **speculation** | no evidence; label speculation. The `Π₂` arithmetical form is noted correctly in block 19 |
| 22 | "Left to Solve 24-hour AI challenge; Bloom flagged the trivial loophole" | **verified** (X post fetched; social source) | x.com/thomasfbloom (28 Nov 2026 post fetched and archived in `grok-dossier/`); explainx.ai; mlq.ai |
| 23 | "Bloom–Sisask announced 5/41" | **reported** | from the white-whale page; between 1/9 and 1/6; needs a primary source. Do not cite as a bound |
| 24 | "Szekeres 1936 conjectured a formula; disproven six years later" | **reported** | white-whale page; historical caution; no primary check yet |
| 25 | "Fekete subadditivity is provably useless at the √log N scale" | **reported/derived** | white-whale page (Opus 5); add as Q2; this is a statement about the tool, not about `r_k` |
| 26 | "N bounded in terms of k: exact formula fracturing into mod-2/mod-6 casework" | **reported/derived** | white-whale page; add as Q3; not progress on #142 |

## The five errors/outdated claims to keep as cautions

1. **1/12 as current** (rows 3, 11) — superseded twice.
2. **k=4 exponent 1/3** (row 5) — the staircase for k=4 is 1/2.
3. **`r_3(100)=30`** (row 12) — true value 27.
4. **"Nobody knows r_3(150)"** (row 13) — false; 35.
5. **"Order of magnitude unknown" unqualified** (row 2) — coarse vs fine.

## The leads worth carrying forward (four live, one cautionary)

1. ~~The **integer-dimension ripple** `ψ(√log N)`~~ — **refuted** (GR97/98: the rounding loss is ≤ 0.102/√ln N → 0); keep only as a cautionary example.
2. The **variational constant** as an infinite-dimensional measure optimization; possible route to the optimal `c_3`.
3. **Digit-weight search** — not EHPS's mechanism: EHPS (arXiv 2406.12290) use a random torus embedding with a 2-D block of measure 7/24 (GR99, CP26); test numerically.
4. **Asymmetric mixed-radix grids** — a concrete construction family to search.
5. The **monster hybrid** (SoS/Lasserre + sliding-window density + shell symmetry) — testable at N≤20.

*All rows are kept; the dump is a mine, not a monument.*

## Extension: second-pass audit and the Neon 4 Wave 4 cross-check (2026-11-30)

This file was built from the 59-block map. A deeper and independent audit of the same
transcript exists in `neon4-dossier/WAVE4_TRANSCRIPT_AUDIT_AND_25_OBJECTS.md`
(Neon 4, Gemini): 12 numbered errors `T01`-`T12`, 12 Lean 4.35.0 theorems (zero `sorryAx`,
zero `Classical.choice`) and 314 exact Rust records over 9 of the 25 proposed variants.
**That audit was in no register.** It is now: `FINDINGS` `NT01`-`NT12` and `BOUND_ZOO`
`NTB01`-`NTB14`.

| this file | Neon row | relation |
|---|---|---|
| row 3, row 11 (1/12 as the current bound) | NT06 | extended: the stale frontier is worse than the exponent |
| row 6 (2.667, 2 sqrt 2) | NT01 | extended: same constants, with the base-2 / natural-log split |
| row 12 (r_3(100) = 30) | NT03 | confirmed and extended (r_3(123) = 32, r_3(211) = 43) |
| row 13 (nobody knows r_3(150)) | NT03 | confirmed |
| row 18 (the integer-dimension ripple) | NT04 | corrected: the rounding wobble vanishes asymptotically |
| - | NT02 | new: the 4.7 x 10^22 crossover is inflated by seven orders of magnitude |
| - | NT05, NT07-NT12 | new: six further errors, including the Klein-bottle witness bug and the missed 1977 literature |

Rows 27-31 below are this seat's own second pass. Each was **executed**, not read.

| # | Claim in the dump | Verdict | Repo / primary source |
|---|---|---|---|
| 27 | Behrend constant 2 sqrt 2 = 2.828 and the EHPS constant 2.667 | **conflict (both sides correct, different log base)** | These are BASE-2 coefficients; the atlas's 2.3548 / 2.220039 / 2.219010 are NATURAL-LOG coefficients. The conversion is exact: 2 sqrt(2 ln 2) = 2.3548200450309493 (natural) and 2 sqrt(2 ln 2)/sqrt(ln 2) = 2 sqrt(2) = 2.8284271247461903 (base 2); 2.667 * sqrt(ln 2) = 2.220423, which is EHPS 2.220039 to the dump's rounding. Reading 2.667 against 2.219010 suggests a 20 percent gain where the real gain is 0.001. `MC17`, `MCC04`, `NT01` |
| 28 | r_3(20) = 9 with witness {1, 2, 4, 5, 10, 11, 13, 14, 20} | **value right, witness invalid** | The set contains (2, 11, 20): 2 + 20 = 22 = 2*11. The other 12 printed witnesses (N = 14, 26, 27, 28, 29, 30, 31, 32, 36, 40, 41, 42) were re-checked and are each 3-AP-free, each of the claimed size, and each matching the OEIS b-file. `MC21`, `NT07` |
| 29 | r_3^KB(20) = 8 because adding 20 creates the twisted progression (10, 14, 20) | **error (method)** | The rule is defined as (2N+2) - (a+c) = 2b but computed with 2(N+2) = 44 instead of 42. Under 42 the reflected pair (10, 14) becomes (11, 7) with midpoint 9, absent from the set; under 44 the equation returns the degenerate triple whose midpoint is an endpoint. The witness IS Klein-bottle-invalid under 42, but through (2, 10, 20), (4, 14, 10), (5, 13, 11), (1, 14, 13) and (14, 4, 20). The value 8 is not established by the dump's argument. `MC22`, `MCC12`, `NT07` |
| 30 | SAT solvers hit a computational wall around N = 123; the range 10^2 <= N <= 10^22 is blind | **error** | r_3 is tabulated exactly to N = 211 and verified DRAT and LRAT proofs are released for the r_3(212) search, so the certified wall is at least 212. `MC19`, `MCC11`, `NT03` |
| 31 | 25 brand-new formalizable open problems, and 25 radical probes | **concern** | Formalizable is not proved. 12 of the 25 are now resolved or sandwiched by the Neon 4 Wave 4 audit (objects 1, 3, 5, 9, 18, 20, 21, 25 fully; 12 and 24 sandwiched) and 13 gaps remain open and preserved. `GA10`, `MC20`, `NT01`-`NT12`, `NTB01`-`NTB14` |

*The dump is a quarry; the atlas is the building. A quarry that is audited twice, by two
seats, must be audited once in the registers.*
