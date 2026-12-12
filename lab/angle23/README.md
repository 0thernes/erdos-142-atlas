# Cutoff doubling and exact interval maxima

[Research note (PDF)](angle23.pdf) · [LaTeX](angle23.tex) · [Rational table](doubling.csv) · [Reproduction script](verify.py)

**Angle 23 · 11 December 2026.** The finite results below leave Erdős #142 open. This work corrects a stale table and extends the formal verification of known interval maxima. No priority claim is made for the values.

## How much does doubling the cutoff cost?

Let β₃(D) be the limiting maximum density when only positive steps through D are forbidden. For Q(D) = β₃(2D)/β₃(D), the exact density ladder through 84 fixes all ratios through 42. The additional rows replace the old seven enclosures at 26–32 and extend the table through 42.

| D | β₃(D) | β₃(2D) | Q(D) |
|---:|---:|---:|---:|
| 26 | 8/27 | 14/65 | 189/260 |
| 27 | 2/7 | 14/65 | 49/65 |
| 28 | 8/29 | 14/65 | 203/260 |
| 29–32 | 10/37 | 14/65 | 259/325 |
| 33–34 | 10/37 | 14/69 | 259/345 |
| 35–36 | 10/37 | 1/5 | 37/50 |
| 37–38 | 10/39 | 1/5 | 39/50 |
| 39–42 | 3/13 | 1/5 | 13/15 |
| 43–45 | 3/13 | [17/91, 5/26] | [17/21, 5/6] |

The last row contains three **enclosures**. The bound 259/325 < 17/21 ≤ Q(D) ≤ 5/6 < 13/15 at D = 43–45 separates these ratios from both preceding groups. In particular, **1/30 ≤ Q(42) − Q(43) ≤ 2/35**. Repetition on a pair of plateaus supplies only one density comparison. Slow variation remains open.

**Computer-assisted inputs.** The [Atlas certificate register](https://github.com/0thernes/erdos-142-atlas/blob/main/BOUND_ZOO.csv) records the upper bounds in B052, ASB10–14, NW11B1, NW14B1–2 and AG21B8. [P23Doubling.lean](P23Doubling.lean) proves ten periodic lower witnesses and the exact arithmetic, then derives each enclosure given upper bounds for every admissible period at the two relevant block starts. The upper certificates were not rerun here. [check_doubling.py](check_doubling.py) checks the supports modulo their periods and every CSV cell with exact fractions.

## How large can a three-free subset of [1,N] be?

| N | r₃(N) | Lean declarations |
|---:|---:|---|
| 51–53 | 17 | `exact51` through `exact53` |
| 54–57 | 18 | `exact54` through `exact57` |
| 58–59 | 19 | `exact58`, `exact59` |

**Proof-checked.** [RothInterval59.lean](RothInterval59.lean) proves these nine equalities in the namespace `RothInterval`. A strictly increasing enumeration represents each subset. The proof checks a lower witness, then excludes every larger size by bounding the diameter of the first extra point together with its predecessors. Reflection forces a dense initial segment in one orientation. The search reuses lower bounds on the diameter of smaller segments and forbids a later site whenever it completes a triple. The induction starts at one point. No table of assumed maxima enters the theorem.

**Computer-assisted counts.** [extremizers.py](extremizers.py) enumerates sets of each possible span with both endpoints fixed, then translates them. At N = 51, 52, 53, 54 it finds 14, 50, 156 and 2 maximizing subsets respectively. Distinct translates and reflections count separately. This is an independent finite computation. The Lean equalities concern maximum size.

## Replay

Run from this directory with Python 3.11 or later and Lean 4.35.0 on the path. There are no Python package or Mathlib dependencies.

```sh
python -B verify.py
```

For the Atlas, also run `python -B check_doubling.py --atlas ../out/beta_decay.json`. The replay compiles the sources one at a time and checks their compiled modules again with `leanchecker`. It audits the displayed axiom lists against the Lean standard set. The replay uses the same kernel implementation. These standalone modules are outside the repositories' pre-existing default build counts.

## Credit and scope

Alexander Stephen Donahue and the collaborative Erdős #142 project. The supplied forensic audit and interactive lab already identified the 17 quotients. The Astra, Neon 4 and Antigravity certificates support the density inputs. The [Grok Atlas draft for 52](https://github.com/0thernes/erdos-142-atlas/blob/92b18b04f5813335ac434f5956959cd1d8e31fb9/lean/GrokMaxCardBitFast52.lean) and the [Ten Frontiers half-split proof through 51](https://github.com/0thernes/erdos-142-ten-frontiers/blob/fd362e1918914be1970697d14cc3e1e63a9bd7ea/TenFrontiers/ExactR3Extension.lean) provide prior formal work. Codex agents developed the diameter proof, verification code and note. For prior numerical results see [Gasarch, Glenn and Kruskal](https://www.cs.umd.edu/~gasarch/papers/3apI.pdf). This is an unrefereed finite verification.
