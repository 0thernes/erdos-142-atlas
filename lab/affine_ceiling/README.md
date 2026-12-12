# A uniform volume ceiling for affine Behrend towers

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [GitHub 0thernes](https://github.com/0thernes)

**12 December 2026 · study v1.0.0 · gap · proof-checked**

[Eight-page preprint](paper.pdf) · [LaTeX source](paper.tex) · [Lean theorems](Ceiling.lean) · [Kernel reports](axioms.txt) · [Exact finite checks](checks.txt)

## How far can repeated affine cuts go?

Each step takes a profile and a scalar. The next profile consists of a moving integral over a low interval and a suffix integral over a high interval. The cut can change at every step. The terminal step can add an apex notch. The [operator](Setup.lean) uses a scaled intercept b and slope s with b ≥ 0, s ≥ 0 and b + s ≤ 2. It includes zero slopes.

* **Uniform rate.** Starting with any fixed finite family of bounded nonnegative integrable profiles and nonnegative scalars, all legal outputs of dimension n have mass at most C · (1151/2000)ⁿ with a single seed-dependent C. See `all_dimensions` and `all_rates`.
* **Uniform deficit.** Suppose a trial rate ρ ≥ 0.5755 admits a starting profile below its own normalized main step. For every side schedule of positive length, the final normalized mass plus the allowed reward divided by ρ is at most 0.5755 − 177911/7948806000. This excludes even equality. See `feedback_bound` and `notch_ceiling`.
* **Scope.** The [original terminal double integral](Notch.lean) is included. The [paper](paper.pdf) explains the coordinate substitutions, the almost-everywhere version for that integral and the use of the [depth reduction theorem](https://github.com/0thernes/erdos-142-atlas/blob/45a8987c0596feee4385531c4fed1047c25d05c6/lab/behrend_depth_limit/joint.tex) for a strict bound on the supremum. These interpretations use written arguments.

This limits one method in roadmap items 8 and 9. It leaves the exact optimum within that method open. The [two-state displacement construction discussed in issue 6](https://github.com/0thernes/erdos-142-atlas/issues/6) has different successor states and falls outside the operator. The result places no upper bound on the maximum size of an integer progression-free set. **Erdős #142 remains open.**

## Proof map

| Step | Files | What to inspect |
|---|---|---|
| Single threshold | [Tight](Tight.lean), [IntegratedTight](IntegratedTight.lean), [MixtureTight](MixtureTight.lean) | Integral at most 387/500, zero slope and arbitrary probability laws |
| Reduction | [Layers](Layers.lean), [Suffix](Suffix.lean), [Budget](Budget.lean) | One threshold distribution for all clipped primitives and a suffix average estimate |
| Actual operator | [Setup](Setup.lean), [Shape](Shape.lean), [Mass](Mass.lean), [Operator](Operator.lean) | Both shape constraints, low cap 1000/1151 and mass budget 557/1000 |
| Iteration | [Iteration](Iteration.lean), [Notch](Notch.lean), [Feedback](Feedback.lean), [Contraction](Contraction.lean), [Ceiling](Ceiling.lean) | Mixed dimensions, area bound 47/3840 and one-sided contraction by 1125/1151 |

The profile encoding stores the low trace at x(t/4) and the high trace at x(t+3) on disjoint copies, with independent endpoint values. The final theorems instantiate all analytic obligations. The formal proof uses no external optimization certificate.

## Reproduction

Use Lean 4.35.0, Python 3.10 or later and a built Mathlib checkout at `56a005855ea17e0b0958f73ec801ae140b0a1679` alongside its dependencies. From this directory run

```text
python -B replay.py /path/to/.lake/packages --lean /path/to/lean
python -B verify.py
tectonic paper.tex
```

[Replay](replay.py) uses a fresh output directory, warnings as errors and an allowlist of propext, Classical.choice and Quot.sound. The recorded run resumed at the final module using the same freshly built dependencies. It checks 15 modules and 45 axiom reports. The independent [fraction checker](verify.py) covers 30,625 parameter triples, 306 profile and cut pairs and 5,425 notch-width samples. Its finite grid does not decide the continuous optimum.

AI-assisted preprint. Independent review and priority remain unverified.
