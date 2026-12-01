# An exact 40-step comparison of all 20 extremal defect sets

The COMB-042 walk starts at the origin of the integer line. Defects occupy a subset of the positive sites 1 through 40. The truncated ternary Cantor set consists of the 15 positive integers in this interval whose base-three digits are all zero or one. Among **all 20 maximum three-term-progression-free subsets** of the interval, this set uniquely maximizes the probability of returning to the origin at step 40. Fifteen other maximum sets concentrate probability into fewer position-and-coin states by the participation-number measure. Moving just one defect attains the smallest participation number in the entire comparison. [Original COMB-042 program](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/7e693dad729317d829d4544b9166845614bc53e3/research/runs/COMB-042_quantum_walk_defects/comb042_quantum_walk.py) · [Archived numerical results](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/7e693dad729317d829d4544b9166845614bc53e3/research/runs/COMB-042_quantum_walk_defects/results/comb042.json)

| Step-40 observable | Ternary Cantor set | Replace site 3 with site 2 | Range over all 20 |
|---|---:|---:|---:|
| Return probability | 0.4440087286 | 0.0185062766 | 0.0160382198 to 0.4440087286 |
| Participation number | 5.3172653886 | 2.5252653160 | 2.5252653160 to 7.8632647152 |
| Raw spatial second moment | 95.4235346252 | 91.4450713046 | 91.1250632169 to 129.0181503228 |

The Cantor return probability is exactly $61024094993/137438953472$. Its participation number is exactly $9444732965739290427392/1776238776027333992179$, ranking sixteenth in ascending order. A path that returns in 40 nearest-neighbor moves reaches distance at most 20, so defects on sites 21 through 40 cannot affect this return probability. Participation samples probability throughout the full reachable region and can be small when the mass concentrates away from the origin.

The Cantor pattern has raw spatial second moment $1639363841935/17179869184$, ranking **thirteenth of 20** in increasing order. Twelve sets have a smaller value and seven have a larger value. Moving the Cantor defects at sites 3 and 9 to sites 2 and 5 gives the unique minimum, $3131033330899/34359738368$. Thus the extrema for return probability, participation number and raw second moment are attained on three different supports. Worldwide priority for these finite rankings is unverified. [Five exact observables for every support](extremal_supports.tsv)

## Reproduction

Lean proves the return-radius statement for every even observation time: at step
$2r$, changing the defect map anywhere outside $[-r,r]$ preserves both returning
amplitudes. At step four, a defect exactly two sites away changes the return
probability from $1/8$ to $5/8$. The formal recurrence uses the same initial
coin and departure-site sign as the exact integer replay.
[ReturnCone.lean](ReturnCone.lean) · [Run the Lean checks](../../scripts/verify_frontier_lean.py)

From the atlas root, run the following command with Python 3.10 or later. The standalone script uses only the standard library. It enumerates all maximum supports, checks the three rankings with exact fractions, verifies the committed table byte for byte, and compares six controls at 20, 40 and 80 steps with the archived measurements. The replay works offline.

```console
python -B lab/comb042_replay/verify.py
python -B lab/comb042_replay/crosscheck.py
```

The independent verifier enumerates the two 20-site halves separately, forbids joining halves that contain a crossing triple, and excludes supports of size 16. A second recurrence computes each coin component from its incoming neighbors on a fixed array. It checks all 20 supports and all 100 exact rational entries against the same TSV. [Independent implementation](crosscheck.py)

### Lean 4 kernel verification

Run from the atlas root with Lean 4.35.0. The standalone file imports Lean, reads the TSV with `include_str`, and elaborates its site lists and nonnegative fractions as Lean constructors. Each theorem below uses ordinary kernel reduction with `decide +kernel`. [Lean source](WalkRankings.lean)

```console
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true lab/comb042_replay/WalkRankings.lean
```

| Theorem in namespace `Comb042` | Checked proposition |
|---|---|
| `supportRows` | All 20 listed supports are distinct, increasing, triple-free 15-subsets of the interval 1 through 40. |
| `checkedWalk` | For every listed support, the explicit signed-integer recurrence at 40 steps gives all five rational observables in its row. |
| `cantorObservables`, `uniqueMaxReturn` | The three stated Cantor values are exact, and only the Cantor support reaches its origin return. |
| `participationRank`, `secondMomentRank` | Respectively 15 and 12 rows have a smaller value, and 4 and 7 have a larger one. |
| `uniqueMinima` | Each stated minimum value belongs to its single specified support. |

Each of the seven `#print axioms` commands reports `[propext, Classical.choice, Quot.sound]`. In a separate copy of the TSV, replacing only the Cantor return value with zero makes its observable identity, the unique-return claim, and the comparison with the signed recurrence fail. The Lean theorems quantify over the imported rows. The two Python enumerations establish that these exhaust all the maximum supports of the interval and exclude size 16. The boundary comparison at step 80 and the upstream decimal measurements are also checked by Python.

The output table lists supports in lexicographic order using one-based site coordinates. Its other columns give exact rational values at step 40. To regenerate the table, add `--write-table`. To compare a second copy of the source data with the replay, supply the file to `--source-json`, or use GitHub CLI to stream the pinned file. The comparison checks all 90 observations against their eight-decimal rounding tolerance.

```powershell
gh api -H 'Accept: application/vnd.github.raw+json' 'repos/0thernes/unsolved-problems-mega-atlas/contents/research/runs/COMB-042_quantum_walk_defects/results/comb042.json?ref=7e693dad729317d829d4544b9166845614bc53e3' | python -B lab/comb042_replay/verify.py --source-json -
```

### Evidence receipt

The original model script and numerical data are pinned to revision `7e693dad729317d829d4544b9166845614bc53e3` of the Unsolved Problems Mega-Atlas. The SHA-256 digests below cover file bytes.

| File | Role | SHA-256 |
|---|---|---|
| [comb042_quantum_walk.py](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/7e693dad729317d829d4544b9166845614bc53e3/research/runs/COMB-042_quantum_walk_defects/comb042_quantum_walk.py) | Original MCode model | `da5147c19ec43bffd262d50791ca2c690263dec9ee4ca6c1156f9cf9afc4e5eb` |
| [source_comb042.json](source_comb042.json) | Original numerical observations | `110067132e8ebec37039b66f91624822821ed129988e4323dda6f121e6a7a469` |
| [extremal_supports.tsv](extremal_supports.tsv) | Atlas exact 20-support replay | `c7583f29a1ffad7a731d3b0a4adfc5bb1b650362f824afa86cfc0e96ab2d1493` |

Alexander Stephen Donahue, *Unsolved Problems Mega-Atlas* (2026), contributed the upstream dataset. This directory reproduces its COMB-042 JSON byte for byte under CC BY 4.0. [Upstream attribution and licensing](https://github.com/0thernes/unsolved-problems-mega-atlas/blob/7e693dad729317d829d4544b9166845614bc53e3/LICENSE) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

## Enumeration and exact evolution

The enumeration visits sites in ascending order. When a site $b$ follows an already chosen $a$, it removes $2b-a$ from future choices. This excludes exactly the ways of completing a nonconstant three-term progression with the new site as its middle term. Every increasing support has one branch, and branches with too few sites left to reach the target are discarded. The search finds no 16-set and exactly 20 distinct 15-sets. Every larger progression-free set would contain a progression-free 16-set. Published sequences independently supply both the optimum size and count at 40. [OEIS A003002](https://oeis.org/A003002) · [OEIS A262347](https://oeis.org/A262347)

The two coin amplitudes at the origin initially equal $1/\sqrt{2}$. After $t$ steps every amplitude has the common denominator $\sqrt{2^{t+1}}$. Given coin numerators $(u,v)$ at site $x$, the next numerators are $u+v$ at $(x+1,1)$ and $s_x(u-v)$ at $(x-1,0)$, where $s_x=-1$ on a defect and $+1$ elsewhere. Each destination coin component has a single predecessor. A move outside $[-60,60]$ discards that component. Squaring the numerators and dividing by $2^{t+1}$ gives exact site-and-coin probabilities $p_{x,c}$.

The source field `ipr` equals $1/\sum_{x,c}p_{x,c}^2$, the participation number in the position-and-coin basis. The conventional inverse participation ratio uses the sum itself. The source field `spread` equals the raw second moment $\sum_{x,c}x^2 p_{x,c}$. The return probability is $p_{0,0}+p_{0,1}$. A change of basis, starting coin, orientation of the defects, time horizon or observable changes the question.

## Corrections to the original interpretation

- The two `optimal_r3_40` and `cantor` rows specify exactly the same support. The six published rows represent five distinct configurations. The two seeded greedy controls contain 9 and 11 defects. The contiguous 15-site control occupies sites 20 through 34. The Cantor defects begin at site 1. Both density and placement matter to the interpretation.
- Before step 61 no amplitude can leave this interval. Every tested set has norm exactly one at step 40. At step 80 all six rows have lost mass at the edges. The free-walk retained mass rounds to 0.99941519 and the Cantor mass to 0.99999000. Extending the interval to $[-80,80]$ restores exact norm one in every step-80 control. The local phase update is unitary, while the finite program discards outward-moving amplitudes.
- The published run defines a Behrend-sphere constructor but never calls it. Its data address a finite Cantor defect experiment. Infinite-time localization, transparency of an actual Behrend medium, and asymptotic bounds for Erdős #142 remain open questions for this experiment. Phase-induced localization and Cantor-patterned spatial coins both have published precedents. The specific claim checked here is the ranking over all 20 extremal supports under the stated dynamics. [Wójcik et al., 2012](https://doi.org/10.1103/PhysRevA.85.012329) · [Andrade and Souza, 2018](https://arxiv.org/abs/1806.04041)
