# Behrend 4c · A comparison of two affine towers

[Six-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Continuous transfer theorem](GreenWolfAsymptotic.lean) · [Original Paper 15 assumptions](../../lean/BEHREND_TRANSFER_STATEMENT_FIDELITY.md)

**11 December 2026.** Alexander Stephen Donahue and the collaborative Erdős #142 Atlas project. Codex agents assisted with the search, proof development, implementation and tests. The integer application is a research proposal awaiting outside review. Erdős #142 remains open.

## What changed

Larger growth rates λ give smaller upper bounds for the base-two Behrend coefficient through $C(λ)=\sqrt{8\log_2(1/λ)}$. The natural-log coefficient is $C(λ)\sqrt{\ln 2}$. The entries below have different proof status.

| Source | λ | Base-two coefficient at that λ | Evidence |
|---|---:|---:|---|
| Atlas Paper 15, MS23B1 | 0.559472 | 2.58899542635… | Conditional on the earlier tower transfer. The natural-log value 2.15548008047… explains S79’s reference to a value below 2.15549. |
| [Alexander LaVerdi](https://github.com/alexanderlvdi/baku-verified-results/blob/c46e51b3626e2715a30a9e473239b3e1e921883b/17-behrend-apex-notch-25857/PROOF_COMPLETE.md) | 0.56029258 | 2.585726525245827… | S79, external depth-two claim |
| [Reid Ryo Kawane v4](https://doi.org/10.5281/zenodo.25081227) | 0.56030279 | 2.585685856360514… | S85, external depth-four claim. [Review scope](https://www.erdosproblemaday.com/submission/rcdd3p) |
| [Parallel five-stage schedule](../behrend_depth5/README.md) | 0.5603029833 | < 2.585685086402 | Separate operator certificate by the collaborating team |
| Six-stage schedule | 0.5603029834 | 2.585685086002783… | AS4CB1 checks the volume recursion. AS4CB2 is the proposed integer consequence. |

[Catalogue 4c](https://teorth.github.io/optimizationproblems/constants/4c.html) marks both external notched towers with asterisks. The label for the [555tery replay](../../seats/astra-constant-replay.md) refers to the repository's local Lean check. The exact base-two threshold there is $2\sqrt{\log_2(250/73)}=2.66530277888\ldots$. Its eventual assertion uses every coefficient strictly above the threshold. Matt Van Horn also [reports a Lean two-band result](https://github.com/mvanhorn/beat-alphaevolve) at about 2.650989, which we did not replay.

The main comparison uses **opposite directions**. A positive lower witness gives λ ≥ 0.5603029834 for the six-stage volume recursion. A positive upper witness gives λ ≤ 0.560302961 for precisely the [published five cuts](https://teorth.github.io/optimizationproblems/constants/4c.html) of Kawane v4. The gap is at least 22.4 parts per billion in absolute rate. This rules out rounding or a finer grid on those same cuts as the whole explanation. Other depth-four schedules remain possible. The upper witness says nothing about an upper bound on $r_3(N)$.

The first six-stage check at 98,304 cells gave 0.560302983. Using 393,216 cells with the same cuts raises that lower certificate to 0.5603029834. The increase over the five-stage certificate is 0.0000000001. These two lower certificates cannot determine which growth rate is actually larger.

## How to check the numerical result

Run these commands in this directory. Python 3.12 and Node.js 25 were used. Each checker uses only its standard library.

```sh
python independent.py
node certify.cjs
node certify.cjs --export traces
python independent.py traces
```

* [certify.cjs](certify.cjs) proposes main profiles by floating-point iteration and quantizes them. Acceptance uses integer arithmetic. The proof covers both traces of every cell and the interior by a secant estimate. A lower target of 0.560303000 and an upper target of 0.560302950 both fail the side test for the generated witnesses. These are negative controls.
* [independent.py](independent.py) checks the stored [refined six-stage](fine.txt.gz), [initial six-stage](six.txt.gz) and [four-stage](four.txt.gz) witnesses by default. It verifies decompressed SHA-256 values, computes the minimum of the signed quadratic on each knot interval and integrates along the notch chords using a cubic primitive. It rejects a corrupted first trace in each direction. With a folder argument it accepts fresh text traces and tests their mathematics independently of the pinned hashes.
* The refined file contains 786,432 integers and each earlier file contains 196,608 integers in cell order, left then right, scaled by $10^{12}$. The profile approximation is allowed to jump. The witness-generating script and the second checker share the main traces and the mathematical problem. They use different enclosures and different side profiles. Both were developed in this project, with no external replication claimed.

See Sections 2 and 5 of the paper for the induction, scaling, directed rounding and controls. The parameter search prepended cuts close to the main cut and used local quadratic fits of the side slack in each parameter pair, working backwards. Only the rational schedule and witness checks support the comparison.

## Lean 4 verification

Use Lean 4.35.0 with a built Mathlib v4.35.0 project at revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep this experiment separate from the Atlas's zero-Mathlib build. The following command compiles sequentially in a temporary directory and checks the axiom reports.

```sh
python replay_lean.py /path/to/project/.lake/packages --lean /path/to/lean
```

| File | Checked statement |
|---|---|
| [GreenWolfMeasure](GreenWolfMeasure.lean) | A finite-additivity argument selects a slope avoiding the even endpoint differences, then a translate with at least the average number of hits. |
| [GreenWolfTorus](GreenWolfTorus.lean) | Normalized Haar measure is invariant under translations and positive dilations. The sup-norm box volume, avoidance and potential slicing are proved. |
| [GreenWolfProduct](GreenWolfProduct.lean) | Product amplification yields the explicit finite lower bound in Section 4. A maximizer exists for the interval extremum. |
| [Asymptotic](Asymptotic.lean) | The integer number of repetitions and the loss from the polynomial factor are controlled for every strictly larger coefficient. |
| [GreenWolfAsymptotic](GreenWolfAsymptotic.lean) | `GreenWolfMeasure.asymptotic_interval` returns a finite subset of the integer interval with the progression predicate and size inequality. |
| [GreenWolfHalfCircle](GreenWolfHalfCircle.lean) | A full example with a closed half-circle recovers the classical coefficient using the transfer and checks both endpoints. |
| [TowerLimit](TowerLimit.lean) | Arbitrarily large dimensions at each smaller positive rate suffice for the limiting coefficient, even when the volume prefactor depends on that rate. |
| [NotchHeight](NotchHeight.lean) | The active apex in height coordinates, including the mixed exponential inequality in Lemma 3.1. |
| [LogSeries](LogSeries.lean) | Axiom-free finite rational checks for the four notched coefficient brackets. Section 5 proves the analytic logarithm remainder. |

For a fixed measurable torus block of dimension $d>0$ and volume $0<v<1$, the transfer assumes a bounded nonnegative measurable potential satisfying the midpoint inequality with squared torus sup distance. It proves the eventual integer bound for each $c>2\sqrt{2\ln(1/v)/d}$. The stronger Euclidean inequality in Section 3 implies this metric inequality. The main unformalized steps are the full geometric construction and thinning argument, the correctness of the numerical enclosures in Lean and their connection to the volume recursion. The result does not establish an end-to-end Lean record.

## Provenance

The argument uses [Green–Wolf](https://arxiv.org/abs/0810.0732), [Elsholtz–Hunter–Proske–Sauermann](https://arxiv.org/abs/2406.12290), [Elsholtz–Roth, Section 6](https://arxiv.org/html/2611.40206v1), LaVerdi’s affine cuts and notch, Kawane’s depth recursion and discontinuous affine certification, and the [White and Claude numerical recurrence](https://github.com/pw/erdosproblemaday-verification/blob/main/142/kawane-v4-depth-four-tower/scripts/k142.py). The six-stage schedule, two-sided fixed-cut comparison, second checker, height-coordinate proof and Lean modules are contributions of this investigation. Priority remains unverified.
