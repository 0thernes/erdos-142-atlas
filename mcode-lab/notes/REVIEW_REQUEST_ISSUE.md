## Finding Class

`concern` (with `gap` and `blindspot` components - see the target list below)

## Target Problem ID, Theorem, or Paper Section

- **Atlas Problem ID:** `COMB-039` (master record *Sharp Quantitative Density Bounds for Szemeredi`s Theorem (k >= 4 Arithmetic Progressions)*`; curated crosswalk relation `primary` to the registry entry `Erdos142.erdos_142`, *Erdos Problem 142*).
- **Artefacts:** `docs/ERDOS_142_LOCAL_DENSITY.md` (white paper), `research/runs/COMB-039_erdos142_local_density/` (probe + evidence + verifier), `docs/ERDOS_142_INTEGRATION_CHECKLIST.md`.
- **Sections under review:** white paper Section 2.2 (Theorem 1, cyclic-cap reformulation), Section 2.3 (Theorem 2, certified sandwich), Section 3.4 (Proposition 5, bounded-period unsoundness), Section 3.5 (Table 4), Section 3.7 (Table 6, the Roth-escape dichotomy), Section 5.1 (terminology conflict), Section 9 (ten-class findings register).

**The parent problem remains OPEN.** This probe does not solve, advance, or approximate Erdos Problem #142. It computes and certifies an auxiliary *local* object and measures the distance from the parent problem. A review that concludes "no progress on #142" is a correct review of this work.

## What is being claimed, precisely

1. **Theorem 1 (cyclic-cap reformulation).** For `k >= 3`, `D >= 1`, writing `cap_{k,D}(Z_p)` for the largest subset of the cyclic group `Z_p` containing no `k`-term progression of common difference in `{1,...,D}`, one has
   `alpha_{k,D} = max_{p >= 1} cap_{k,D}(Z_p) / p`,
   where `alpha_{k,D}` is the maximal density of a subset of `Z` with no `k`-term progression of common difference in `{1,...,D}`.
   *Proof given:* (i) a `p`-periodic admissible set of integers corresponds exactly to a `cap_{k,D}`-admissible residue set in `Z_p`; (ii) the admissible sets form a shift of finite type, the density functional is continuous on it, and every nonempty closed shift-invariant subset of a finite alphabet contains a periodic point, so the maximum density is attained at a periodic set.
   **Requested:** check the compactness/continuity step in (ii) in particular, and check that the periodic-point lemma is applied to the right invariant set.

2. **Theorem 2 (certified sandwich).** For every `k,D` there are a rational `p/q`, a potential `h` on the constraint graph with `h[v] >= h[u] + q*bit(v) - p` on every edge, and an explicit periodic witness word of density exactly `p/q`; hence `alpha_{k,D} = p/q`.
   **Requested:** confirm that summing the edge inequality around a cycle yields the density bound, and that the potential certificate is a sound *upper* bound certificate (not merely a feasibility witness).

3. **New exact values** (each with both certificate halves independently re-checked): `alpha_{3,14} = alpha_{3,15} = alpha_{3,16} = 6/19`; `alpha_{4,7} = alpha_{4,8} = 6/11`; `alpha_{5,6} = 11/17`.

4. **Complete classification.** All `256` difference families `F subset {1,...,8}`: exactly `54` have density `4/9`, `202` exceed `4/9`, `0` fall below; the `13` minimal families at `4/9` and `19` maximal families above `4/9` are listed in the white paper and were recomputed by a decision procedure different from the one that produced them.

5. **Proposition 5 (bounded-period witness search is unsound).** At `D = 12` the exact density is `56/177`, but the best witness of period at most `40` has density `6/19`; the gap is exactly `2/3363` (about `5.95e-4`). The optimum requires period `177`. The earlier short-witness search used periods `1..14` and happened to give the correct frontier for `{1,...,8}`, but the method is not sound in general.

6. **Roth-escape observation.** At `D = 12` the certified extremizer contains a 3-term progression of common difference `13`, so it is **not** free of 3-term progressions. In the cyclic-group language, the local extremizer is not a Roth-type set: it exploits the restriction to small differences rather than evading progressions altogether. The white paper quantifies this against the exact cyclic cap function `cap_3(Z_p)` computed by integer programming.

7. **Terminology conflict.** O'Bryant's `r_{k,D}(N)` (arXiv:0811.3057) counts subsets with no `k`-term **polynomial** progression of degree at most `D`, which is a different object from the difference-bounded `alpha_{k,D}` studied here; the two coincide only at `D = 1`. The probe reserves the symbol `alpha_{k,D}`. **Requested:** confirm this reading of O'Bryant's definition and that the distinction is correctly drawn.

## Technical Critique & Primary Citations (DOIs / arXiv IDs)

Specific claims for which a critique would be most valuable:

| # | Claim | Where | Why it matters |
|---|---|---|---|
| 1 | The cyclic-cap reformulation (Theorem 1) and its proof | white paper Section 2.2 | It is the structural bridge that makes the local function computable by finite integer programs; if the proof has a gap, the subsequent interpretation weakens. |
| 2 | The Roth-escape observation at `D = 12` and the cap function `cap_3(Z_p)` | probe results `results/roth_escape.json` | This is the paper`s main qualitative claim beyond the tables: it says the local extremizers live in a different regime from the global ones. The exact values of `cap_3(Z_p)` should be checked against the literature. |
| 3 | Proposition 5 (the `2/3363` gap) | white paper Section 3.4 | A quantified methodological warning about bounded-period witness searches; the exact gap should be re-derived. |
| 4 | The boundary of the tail (periods `p > 60`) | white paper Section 3.5 limitations | The paper deliberately does **not** claim the tail is closed. A reviewer with a sharper Roth-type bound could close it or show it is not closable this way. |
| 5 | The claim that no bound on `r_k(N)` is improved | Section 6 and Section 10 | A false claim here would be the most serious possible defect. Please check it independently against the cited literature: Bloom-Sisask, Kelley-Meka, Leng-Sah-Sawhney, Elsholtz-Hunter-Proske-Sauermann. |

Primary sources most relevant to a critique:

- P. Raff and D. Zeilberger, *Finite Analogs of Szemeredi`s Theorem*, arXiv:0907.2831 (the bounded-difference slope `alpha_{k,D}` and eventual additive periodicity).
- B. O`Bryant, *Sets of integers that do not contain long arithmetic progressions*, arXiv:0811.3057 (the differing `r_{k,D}` convention; Rankin and Behrend constructions).
- J. Leng, A. Sah and M. Sawhney, *Improved Bounds for Szemeredi`s Theorem*, arXiv:2402.17995 (for `k >= 5`: `r_k(N) << N exp(-(log log N)^{c_k})`).
- T. Bloom and O. Sisask, *Breaking the logarithmic barrier in Roth`s theorem on arithmetic progressions*, arXiv:2007.03528; Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, arXiv:2302.05537; T. Bloom and O. Sisask, *An improvement to the Kelley-Meka bounds on three-term arithmetic progressions*, arXiv:2309.02353.
- T. F. Bloom, *Erdos Problem #142*, https://www.erdosproblems.com/142 (parent problem, prize and status).

## How to check it yourself

~~~bash
python research/runs/COMB-039_erdos142_local_density/mcode_verify.py --all
~~~

The command exits non-zero on any disagreement and prints the certificate checks for every published density, the 256-family table, the frontier comparison, the bounded-period sweep and the `r_k(N)` cross-validation.

## What would count as a refutation

- A potential certificate that fails on any edge of the constraint graph for a published density.
- A published witness that contains a `k`-term progression of difference in `{1,...,D}`.
- An integer program over `Z_p` (or any other construction) attaining a density above a published `alpha_{k,D}`.
- A periodic admissible set of `Z` of density above a published `alpha_{k,D}`.
- A counterexample to Theorem 1 `s reformulation or to Theorem 2`s sandwich.
- Any instance in which this work`s claims to improve a bound on `r_k(N)`.

Please use the **Status Update / Falsification** or **Academic & Formal-Verification Review** issue templates and cite primary sources. Per the repository`s trunk workflow, reviews are conducted via GitHub Issues rather than pull requests.
