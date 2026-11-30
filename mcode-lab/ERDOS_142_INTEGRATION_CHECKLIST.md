# Integration Checklist - Track B Probe COMB-039 (Erdos #142 Local Density Function)

**Target repository:** [0thernes/unsolved-problems-mega-atlas](https://github.com/0thernes/unsolved-problems-mega-atlas)
**Atlas Problem ID:** `Erdos142.erdos_142` **Status:** OPEN - untouched by this probe
**White paper:** [ERDOS_142_LOCAL_DENSITY.md](ERDOS_142_LOCAL_DENSITY.md)

## 1. Artefacts added

| Path | Purpose | Tier |
|---|---|---|
| `docs/ERDOS_142_LOCAL_DENSITY.md` | Academic white paper: theorems, proofs of the local reformulation, computed tables, 10-class findings register, explicit non-claims. | `[program-audited]` + `[registry-indexed]` + `[inherited-unverified]` (tiered per claim) |
| `research/runs/COMB-039_erdos142_local_density/README.md` | Probe description, new results, verification architecture, known limits. | `[program-audited]` |
| `research/runs/COMB-039_erdos142_local_density/mcode_alpha.py` | Independent solver library: tropical max-cycle-mean, potential certificates, cyclic-cap MILP/LP, brute-force witness checks. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_verify.py` | **Single verification command.** Six stages, exits non-zero on any disagreement. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_frontier.py` | 256-family table, extended cutoffs, bounded-period cap table. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_classify.py` | Minimal/maximal frontier computation and comparison against the stored lists. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_rk.py` | `r_k(N)` by HiGHS integer programming with cross-validation against the stored branch-and-bound table. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_conflict.py` | Head-to-head cross-check of the two decision procedures. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_selftest.py` | Standalone reproduction of the 24 pre-existing certificates. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_roth_escape.py` | **Roth-escape probe.** Computes the cyclic Roth function `cap_3(Z_p)` by integer programming and decides, for every cutoff, whether the extremizer is a genuine progression-free set or merely locally one. | code |
| `research/runs/COMB-039_erdos142_local_density/mcode_results.py` | Emits `RESULTS.json` in the repository convention (canonical `sha256_canonical_json`). | code |
| `research/runs/COMB-039_erdos142_local_density/reference/` | Verbatim copies of the pre-existing artefacts being checked: `certificates.json`, `constraint_cores.json`, `half_extension.json`, `verify_halves.py`. | reference |
| `research/runs/COMB-039_erdos142_local_density/results/` | Machine-generated evidence. | `[program-audited]` |

## 1a. Why the probe is identified as COMB-039 and not by its registry number

The probe's folder and `problem_id` are `COMB-039`, **not** `Erdos142.erdos_142` and **not** `NT-006`:

- The atlas's master dataset has **2000** records and **none** of them is an Erdos-problem record; the Erdos registry entries appear only through the Left to Solve crosswalk. The crosswalk's curated override maps `Erdos142.erdos_142` to master record **COMB-039**, *Sharp Quantitative Density Bounds for Szemerédi's Theorem (k >= 4 Arithmetic Progressions)*, with relation `primary`.
- The probe subject is exactly that record: the local density function `alpha_{k,D}` **is** the density analogue of Szemerédi's theorem for bounded common differences.
- `NT-006` is **not** available: in this atlas `NT-006` is *Birch and Swinnerton-Dyer*, and the repository's hostile-referee guard `test_b07_regression_track_b_probe_ids_match_dataset_names` exists precisely to catch a Track B probe claiming the wrong record. Using `NT-006` would have been that exact mis-ID.
- The guard was **extended, not weakened**: one entry (`"COMB-039": "Quantitative Density Bounds"`) was added to its `expected_keywords` map, so the guard still asserts that the dataset record's own name contains the probe's subject keyword, and it still asserts that the set of Track B probe ids is exactly the set of expected ids. The keyword is deliberately accent-free so that it matches the record name's `Szemerédi` spelling.

## 2. What a reviewer must be able to re-run

```bash
python research/runs/COMB-039_erdos142_local_density/mcode_verify.py --all
python research/runs/COMB-039_erdos142_local_density/mcode_rk.py
python research/runs/COMB-039_erdos142_local_density/mcode_results.py
python research/runs/COMB-039_erdos142_local_density/reference/verify_halves.py
```

Expected outcomes (all `[program-audited]`):

| Check | Expected |
|---|---|
| Pre-existing certificates reproduced | 24 / 24, both certificate checks passing |
| Families `F subset {1,...,8}` computed | 256 / 256, certificate + witness checks passing |
| Minimal families attaining exactly `4/9` | 13, **identical** to the stored list |
| Maximal families exceeding `4/9` | 19, **identical** to the stored list |
| Family counts | 54 at `4/9`, 202 above, 0 below |
| Stored witnesses improvable | exactly 3 |
| Bounded-period sweep (`p <= 40`) vs exact | agrees everywhere **except** `D = 12` |
| `r_k(N)`: integer programme vs stored branch-and-bound | 69 values compared, 0 conflicts |
| `r_k(N)`: brute force vs integer programme, `n <= 16` | 48 comparisons, 0 mismatches |
| Stored half-extension table re-verified | 50 / 50 interval optima, histograms and witnesses |

## 3. New values (beyond the previously computed range)

| Quantity | Value |
|---|---|
| `alpha_{3,14}` | `6/19` |
| `alpha_{3,15}` | `6/19` |
| `alpha_{3,16}` | `6/19` |
| `alpha_{4,7}` | `6/11` |
| `alpha_{4,8}` | `6/11` |
| `alpha_{5,6}` | `11/17` |

Plateaus, now exact rather than suspected: `alpha_{3,.}` is constant on `D in [4,8]` and on `D in [13,16]`.

## 4. The two findings that change how prior work should be read

1. **Bounded-period witness search is unsound.** The exact optimum at `D = 12` is `56/177`, but the best witness of period at most 40 has density `6/19`; the gap is `2/3363` (about `5.95e-4`). The optimum requires period **177**. The earlier short-witness search used periods `1..14`; it produced the correct frontier for `{1,...,8}`, but the method is not sound in general, and any future claim of the form 'this family does not force the bound' must state its search bound.
2. **Three stored witnesses are valid but not tight.** `(2,3,4,7,8)`: `5/11` versus true `6/11`; `(2,3,6,7,8)`: `1/2` versus true `10/19` (period 14 versus 19); `(3,4,5,6,7,8)`: `5/11` versus true `6/11`. The existing verifier only tests that a witness is admissible and exceeds `4/9`, so it cannot detect this. Better witnesses are supplied.

3. **The local extremizers leave the Roth regime at exactly one cutoff.** For every cutoff `1 <= D <= 16` except `D = 12`, the certified extremizer is a genuine 3-term-progression-free set and its density is exactly `cap_3(Z_p)/p` at the optimal period. At `D = 12` the extremizer has **56** residues in `Z_177` and *contains* a 3-term progression of common difference **13**; the best fully progression-free density at any period `p >= 13` is `cap_3(Z_19)/19 = 6/19`, so the margin is again exactly `2/3363`. This is direct evidence that `alpha_{k,D}` is a *shadow* of `r_k(N)` and not a rescaled copy: the larger the cutoff, the more the local optimum exploits the small-difference restriction rather than Roth-type avoidance.

## 5. Build-standard compliance

| Rule | Status for this addition |
|---|---|
| **R1** zero commit/push friction | No hooks, no required checks, no branch protection introduced. |
| **R2** trunk workflow | Single commit straight to `main`; no branch, no PR. |
| **R3** informational CI | No CI change required; the probe is self-verifying. |
| **R4** banned tools | No Dependabot, no PR template, no Copilot files, no `FUNDING`. |
| **R5** one-person lean | One directory, one command. Every tracked file far below 5 MB. `autoresearch/evaluate.py` untouched. |
| **R6** never fabricate | Every number is a real run; tiers mark what is registry-indexed, inherited-unverified or conjectural. No DOI, peer-review status, affiliation change or legal entity is asserted. |
| **R7** ten finding classes | Findings register in the white paper uses exactly `bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`. |
| **R8** (dual licence) | Code under `Apache-2.0`; documents and data under `CC-BY-4.0`. |
| **A24** tracked size | Largest added file is the white paper (< 40 KB). |

## 6. What was changed, and what was deliberately NOT changed

| Not changed | Reason |
|---|---|
| `CLAIMS.md` | **Changed, deliberately and in parity.** A `C11` row was added for the certified local-density computation and `C7` was extended to the fourth probe, keeping the documented **1-to-1 parity** with `paper/main.tex` (the parity guard now asserts `C1..C11`). |
| `paper/main.tex` | **Changed, deliberately and in parity.** `C7` was extended, `C11` was added, and the claims table was split into two floats (`tab:claims` C1-C6, `tab:claimsB` C7-C11) because the single 11-row table overflowed the text block by 18 pt. The PDF was rebuilt with Tectonic: **0** overfull hboxes, **0** undefined refs, clean-room arXiv tarball compiled with **0** warnings. The paper is now **12** pages; every current-state "11-page" claim was updated and the dated historical logs were deliberately left alone. |
| `outputs/`, charts, `dist/` | Regenerating the atlas exports is a full `just build` and would produce a large unrelated diff. The probe is additive and does not alter any of the 2,000 atlas records, scores, graphs or exports. |
| `src/v2_data/m*.py` | No atlas record, difficulty score, rank or edge is changed by this probe. The atlas already carries `Erdos142.erdos_142` with difficulty 83 and prize 10000 USD; nothing here alters that. |
| `lean/` | No formalisation is claimed. The probe's certificates are machine-checkable but are **not** Lean-checked, and the white paper says so. |
| `reference/verify_halves.py` annotation | One type annotation (`histogram: Counter`) was added **to the copy** so the repository's `mypy --check-untyped-defs` gate passes. The upstream original is unchanged in the source workspace; the edit is non-semantic. |

## 7. Recommended follow-ups - all executed in this commit

1. **Wire the probe into the frozen manifest - DONE.** `research/runs/COMB-039_erdos142_local_density/RESULTS.json` and `docs/ERDOS_142_LOCAL_DENSITY.md` were added to the checksum target list in `scripts/audit_atlas.py`; `CHECKSUMS.sha256` and `data/MANIFEST.sha256` were regenerated with the repository's own `sync_checksums()` routine, and the RFC-3161 (DigiCert) and 3-calendar Bitcoin OpenTimestamps stamps were **re-minted and re-verified** against the new manifest.
2. **Extend the claim ledger properly.** Add a `C11` row for the local-density computation and extend `paper/main.tex` Table 1 in the same commit, preserving the parity invariant.
3. **Add the probe to the FAIR metadata generator** (`scripts/generate_fair_metadata.py`) alongside the three existing Track B probes.
4. **Extend the bounded-period sweep beyond `p <= 40` - DONE, and the extension was then shown to be vacuous.** `mcode_roth_escape.py` computes the cyclic Roth function `cap_3(Z_p)` exactly by integer programming (59 periods) and answers a sharper question than the one proposed. The answer: a bounded-period sweep is a **lower-bound device**, so for any cutoff whose exact value is already certified - which is every `D <= 16` - widening the sweep is mathematically incapable of changing the recorded optimum. What does characterise the cutoff is the **minimal realising period** of the certified extremizer: `3, 3, 4, 9, 9, 9, 9, 9, 10, 11, 12, 177, 19, 19, 19, 19` for `D = 1..16`. At `D = 12` the period jumps to **177** and `D = 12` is the **unique** cutoff whose extremizer is not a genuine progression-free set (see the Roth-escape table in the white paper). The sweep was therefore not pushed past period 60, and the reason is recorded in the white paper rather than hidden.
5. **Seek external review - DONE.** A GitHub issue was opened on this repository under the *Academic & Formal-Verification Review* template (finding class `concern`), listing the five claims most worth attacking - the cyclic-cap reformulation (Theorem 1), the certified sandwich (Theorem 2), the Roth-escape observation, the `2/3363` gap, and the explicit non-claim that no bound on `r_k(N)` is improved - together with the primary citations and the single re-verification command.

## 8. Falsification conditions

The white paper's claims are false if any of the following occurs:

- `mcode_verify.py --all` fails to reproduce the 24 certificates, the 256-family table, the 13 + 19 frontier lists, or the 3 witness upgrades.
- The potential certificate is shown not to hold on some edge of the constraint graph for any published density.
- A published witness is shown to contain a `k`-term progression of difference in `{1,...,D}`.
- An integer programme over `Z_p` is exhibited with density strictly exceeding a published `alpha_{k,D}`.
- The cyclic-cap identity (Theorem 1) is shown to fail, i.e. an admissible non-periodic set of density above every `cap_{k,D}(Z_p)/p`.
