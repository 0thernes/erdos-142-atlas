# Five research questions on progression-free intervals

**Study edition 1.1.0 · 20 December 2026 · Alexander Stephen Donahue**
Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

[Erdős problem 142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the largest size $r_k(N)$ of a subset of an interval of length $N$ without a nonconstant $k$-term arithmetic progression. The full question remains open. The papers below separate new formal results from analytic arguments still under review. They are AI-assisted, unrefereed manuscripts. This edition makes no priority claim.

| Question | Result | Evidence |
|---|---|---|
| 1. Can three intervals beat the two-interval density with the same one count? | Yes. For $q=63t$ take $[0,30t),[32t,36t),[57t,61t)$. The density gain over $3/5$ is $1/315$. | [Digit argument](digits/paper.pdf) · [Lean](digits/SingleWeight.lean) · [Exact cells](digits/cells.py) |
| 2. Can the concentration factor be formalized? | Yes. For $N\ge 2^{4096}$ the lower bound below holds with the same exponential coefficient and a power of $-1/3$ on the logarithm. | [Concentration paper](concentration/paper.pdf) · [Lean](concentration/SharpReal.lean) |
| 3. Is the earlier allowance 20 necessary? | The optimal constant for all radices is 1, even when only odd radices are tested. | [Upper bound and attainment](digits/SharpBound.lean) · [Proof](digits/paper.pdf) |
| 4. Does the corrected signed-memory witness give an integer bound? | A computer-assisted derivation proposes the bound at $C=2.505332198192$. The analytic construction of compact row data remains a paper argument. | [Draft](transfer/paper.pdf) · [Formal implication](transfer/Transfer.lean) · [Margins](transfer/margins.log) |
| 5. Do the lower and upper estimates match? | No. The conditional three-term upper exponent range extends to $\beta<500000/1856413$. The gap to $1/2$ remains. | [Draft](matching/Projection.pdf) · [Formal scalar inequalities](matching/Scalar.lean) · [Exact parameters](matching/verify.py) |

## What the formal interval bound says

Write $L=\log_2 N$. The quantity on the right comes from selecting both an exact upper-band count and an exact inner squared norm using their variances.

$$
r_5(N)\ \ge\ \frac{N}{10307921510400\, L^{1/3}}\,2^{-6(\log_2(5/3))^{1/3}L^{1/3}}.
$$

The earlier formal bound paid $L^{-2/3}$. The [concentration proof](concentration/README.md) verifies the improvement for the original two-interval construction. The new three-interval density does **not** enter this formula. The earlier paper already suggested the concentration step. The advance here is the formal proof with an explicit threshold and constant.

The digit test applies to the base-$q$ digits of doubled equal-weight words. The sharp example at radix five excludes every positive-step five-term progression before the weight test. The best error for sufficiently large radices and the optimal one-count density for arbitrary alphabets remain open. See [definitions and replay](digits/README.md).

## Where the three-term arguments stop

[Integer transfer](transfer/README.md) uses the corrected version 3 witness for a particular tower. The exact checker covers 67,915 ordinary nodes and 19 marked knots. Lean proves an eventual inequality for Mathlib's interval Roth number given measurable positive-mass sets with the specified compactness and energy conditions. The manuscript bridges the two using interpolation, marked concavity, a carry analysis and removal of boundaries. A full formal derivation of those hypotheses from the witness remains outstanding.

[Projection and interval transfer](matching/README.md) depends on Lewis's kernel, packing, sampling and interval arguments. The fractional interpolation calculation changes the earlier strict threshold by $240000/137851660141$. Lean checks the scalar inequalities and the exact script checks vertices, rays and parameter tests. The note explains the coordinate-restriction problem with a stronger attempted estimate. Neither endpoint is claimed at equality for its respective method.

In terms of $\log(N/r_3(N))$, even taking both drafts at face value would only bound the deficit below by a constant times $(\log N)^\beta$ and above by a constant times $(\log N)^{1/2}$. The difference of the limiting powers is $856413/3712826$. The interval transfer used here gives $\beta<1/(2+A)$ with $A>3/2$. Even ideal parameter tuning under that constraint would leave $\beta<2/7$. Reaching a square-root deficit requires changing an argument upstream of that scalar optimization.

**A sharper limit on this method.** For this fixed-rank pair of experiments, testing just the high gain at zero and the low gain at $B=3A/2$, $g=0$ gives $A>2000000/1168141$. The [formal obstruction](matching/Ceiling.lean) bounds $1/(2+A)$ strictly below $1168141/4336282$, about $0.269387692$. This leaves less than $0.000052$ of possible improvement above the conditional threshold within those hypotheses. The paper shows how the two tests imply the normalized hypotheses. The ceiling concerns the method alone.

## How to audit the package

Read [the verification protocol](VERIFICATION.md) before replaying a result. It distinguishes checks on recorded evidence from recompilation in empty directories. The evidence in the December 17 transcripts belongs to the original proof sources. The verification update retains those sources and records the new checks separately.

Use the four study guides linked above. The digits proof needs only Lean 4.35.0 and Python. The other studies use the pinned Mathlib revision 56a005855ea17e0b0958f73ec801ae140b0a1679. The transfer checks additionally need the pinned version 3 verifier and witness. Each paper includes its TeX source. Keep the digit certificate tables with their manuscript. [Digit replay](digits/proof-receipt.txt) and [concentration replay](concentration/proof-receipt.txt) include the retained build hashes and completed per-module kernel checks. The receipts concern the listed sources. A new replay from a clean directory is the independent check.

The [earlier prefix proof](https://github.com/0thernes/erdos-142-atlas/tree/f351a595c3b3a21bff4e5ba3331e5bd1cf0ec76a/lab/prefix_barrier) and [uniform bound](https://github.com/0thernes/erdos-142-atlas/tree/3d84b66a678c2cabe984d8d3dd3ed3d53c7589d5/lab/five_uniform) retain their original statements. The corrections and proofs here have their own study version.
