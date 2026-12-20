# Prescribed prefix counts in infinite sets without three-term progressions

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · [0thernes](https://github.com/0thernes)

[Paper](Prefixes.pdf) · [LaTeX](Prefixes.tex) · [Lean replay](replay.txt) · [Independent enumeration](finite.txt) · [Roadmap audit](campaign.md)

**Proof-checked · SP-46.** Write $r(N)=r_3(N)$ for the largest size of a subset of $[0,N)$ containing no nonconstant three-term progression. The [Opus dossier question](https://github.com/0thernes/erdos-142-atlas/blob/330c4caeb50f80bd4de83d88c0cdbae0157d4e8c/research_notes/Erd%C5%91s%20142%20Opus%20research%20dossier/91_subproblems_attack_plans.md#L1210-L1219) asks how well one infinite set can track this function.

* **Optimal limsup equals one.** Fix any free binary prefix, including its zeros, and any countable family of unbounded sets of lengths. There is a single infinite free continuation whose normalized prefix counts have every point of $[0,1]$ as a subsequential limit along each member of the family.
* **Prescribed counts.** Choose an unbounded set of lengths $E_i$ and a target $b_i$ in $[0,1]$ at every stage. One infinite continuation has strictly increasing $H_i$ in $E_i$ with normalized count within $2/(i+1)$ of $b_i$. The order of the quantifiers matters. The length sets and targets are fixed before the continuation is chosen.
* **Uniform lower bound.** A different infinite set satisfies $4|A\cap[0,N)|\ge r(N)$ for every $N$. Its liminf is exactly one quarter. The [strict quarter theorem](../strict_quarter/README.md) subsequently improved this lower bound with a different set. The exact supremal liminf and the asymptotic equivalent requested by [Erdős #142](https://www.erdosproblems.com/142) remain open here.

The proof counts crossing progressions after a random translation. Each triple involving one old site and two prospective sites can exclude just one translation. A separate argument bounds the cost of cutting a ternary block, using the true finite optimum for its unseen tail. [Moser](https://doi.org/10.4153/CJM-1953-027-0) and [Shkredov](https://doi.org/10.1070/RM2006v061n06ABEH004370) give historical context for the block method. Priority has not been established. Codex assisted with the arguments, formalization, manuscript and verification. The results are separate from the historical Dossier theorem counts.

## Proof map

| Claim | Declarations | Scope |
| --- | --- | --- |
| Translation estimate | [Peak.shift](Shifts.lean) | Finite, exact integer inequality |
| Extension with a fixed prefix | [Peak.prune](Peak.lean), [Peak.sparse](Roth.lean), [Peak.extension](Limit.lean) | All sufficiently large lengths, via Mathlib's Roth theorem |
| Arbitrary integer counts | [Peak.targeted](Thin.lean), [Peak.schedule](Schedule.lean), [Peak.scheduled](Limit.lean) | Nested extensions with an unbounded union |
| Real targets and cluster sets | [Peak.profile](Profile.lean), [Peak.clusterFamily](Cluster.lean) | Explicit tolerances and arbitrarily late hits |
| All-length factor four | [Uniform.uniform_four](Uniform.lean) | Lean standard library only |
| Exact liminf for the construction | [Uniform.sharp](Sharp.lean) | Uses Mathlib's Behrend lower bound |

## Reproduction

Use Python 3.10 or newer, Git, Lean 4.35.0 and a clean checkout of [Mathlib at 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). In that checkout fetch the build cache with `lake exe cache get`. The following commands run from this directory. If Lean is managed by elan, pass the absolute path of the actual toolchain executable with `--lean`.

```text
python -B check.py
python -B replay.py /path/to/mathlib4 --lean /path/to/lean
tectonic Prefixes.tex
```

The replay checks the Mathlib revision and toolchain, compares the enumeration with [finite.txt](finite.txt), and builds the ten local modules in a new temporary directory. It checks each public theorem's dependencies against the set consisting of `propext`, `Classical.choice` and `Quot.sound`. Mathlib and its dependencies are trusted at the stated version. The included [transcript](replay.txt) records the exact Lean source hashes. The [independent check](check.py) covers finite examples only.

The [file identifiers](IDENTIFIERS.md) are intrinsic Git content identifiers. They do not establish an archive visit. No paper DOI is assigned in this package. The DOI for a prior Dossier release identifies a different work.
