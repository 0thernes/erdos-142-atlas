# A three-fibre obstruction for reducible sets on the two-dimensional torus

**Alexander Stephen Donahue** · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington

[Preprint](Torus.pdf) · [LaTeX](Torus.tex) · [Roadmap audit, angles 8–28](Roadmap.md) · [Zenodo DOI `10.5281/zenodo.25120734`](https://doi.org/10.5281/zenodo.25120734) (Concept `10.5281/zenodo.25120733`)

A point is free if it is not the midpoint of two distinct members of the set. A set is reducible if every nonempty finite subset has a free point. Write $M(m,2)$ for the greatest size of a reducible subset of the square grid modulo $m$, and $v_2$ for the supremum of the normalized areas of measurable reducible sets on the two-torus.

## What the proofs establish

| Statement | Evidence |
|---|---|
| $M(7,2)=19$ | [Lean theorem and witness](Main.lean) with the [pure-kernel refutation](Grid.lean) (zero `bv_decide` / LRAT trust axioms). A separate enumeration finds 8,742,384 extremizers in 89 affine orbits. |
| A line of three fibres of sizes 18, 19, 19 is impossible | Two C++ calculations. [Direct search](Strong.md) makes 153,963 final peeling tests. [Projected search](Projection.md) starts with 952,919,856 choices, retains 37 paths after nine steps and none after ten. A valid order would need 38 steps. |
| $M(21,2)\le163$ | [Quotient weights](Quotient.lean) under the finite hypotheses. With a full fibre, the other eight fibres split into four pairs of total size at most 36 each. Without one, the total is at most 162. |
| The only possible sizes at 163 are one 19 with eight 18s, or two 19s with a collinear 17 and six 18s | [Rigidity](Rigidity.lean) under the same hypotheses. Both profiles force a line of sizes 19, 18, 18. Whether either can occur remains open here. |
| $v_2\le163/441$ | The [paper](Torus.pdf) averages intersections with translates of the 441-point grid. This improves the $2/5$ upper bound in [Elsholtz and Roth, §7](https://arxiv.org/pdf/2611.40206v1#page=26) by $67/2205$. |

The [first calculation](Fibres.md) gives the intermediate bound 166. The stronger searches use a common affine reduction and different implementations. The [Lean invariant](Projection.lean) explains why ignoring deletions from the smaller fibre gives a sound test. The concrete searches, the translation argument and the full area theorem are outside the Lean proof. The exact torus area and the asymptotic question in [Erdős #142](https://www.erdosproblems.com/142) remain open here.

## Reproduce the checks

Use Python 3.12, Git, elan with Lean 4.35.0, and a C++20 compiler named g++ or set CXX to the executable. Start in this directory. A prebuilt checkout of the stated Mathlib commit can replace the first five commands.

```sh
git clone https://github.com/leanprover-community/mathlib4.git ../mathlib-r7
cd ../mathlib-r7
git checkout 56a005855ea17e0b0958f73ec801ae140b0a1679
lake exe cache get
cd -
python replay.py --mathlib ../mathlib-r7
python replay.py --cpp
```

The script builds in fresh temporary directories. For a local optimized C++ run add `--march-native`. It compares all count lines with [fibres.txt](fibres.txt), [stronger.txt](stronger.txt) and [Projection.txt](Projection.txt), ignoring timings and trailing spaces. The [Lean transcript](checks.txt) records ten modules and 25 dependency reports. A line containing just a theorem name means that Lean reported no axioms.

**Trust.** No proof placeholders, hand-written axioms, `bv_decide` calls, or compiled-reflector escapes occur in the Lean sources. In v1.1.0, `Grid.lean` replaced the original `bv_decide` tactic (`R7.grid_unsat._native.bv_decide.ax_1_5`) with an explicit 49-subtree branch-and-bound certificate checked purely inside the Lean 4 kernel (`decide +kernel`), so every reported Lean theorem (`R7.grid_unsat`, `R7.triangle`, `R7.upper`, `R7.maximumCardinality`, and all companion lemmas) depends strictly on standard Lean 4 foundations (`[propext, Classical.choice, Quot.sound]` or a subset). The replay script enforces `deps ⊆ ALLOWED` with zero extra trust exceptions.

To rebuild the paper run `tectonic Torus.tex`. The [manifest](SHA256SUMS.txt) covers all files here except itself. The intrinsic content identifier of the distributed PDF is `swh:1:cnt:8a6534b36aed807094319e5d1b7435ad1aa7b0b1`. This identifier can be computed offline and does not by itself establish archival.

Version 1.1.0 · 14 December 2026 (pure-kernel `Grid.lean` upgrade eliminating `bv_decide` TCB) · Unrefereed research preprint. OpenAI Codex and Antigravity assisted in proof search, programming, formalization and manuscript preparation. Priority has not been independently established. The preprint is available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The software is under the [Apache License 2.0](LICENSE).
