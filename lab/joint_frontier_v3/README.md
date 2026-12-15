# Sharp uniform coefficients for progression saturation and weighted adjacent gaps

**Alexander Stephen Donahue** · Independent Researcher, Spokane, Washington · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)

Local working paper, edition 3 · December 11, 2026

[PDF](main.pdf) · [Single-file LaTeX](main.tex) · [Verification receipt](verification.json) · [Research ledger](audit/roadmap.md) · [Release status](deposit/STATUS.md)

The asymptotic formula for the maximum size rₖ(N) requested by [Erdős #142](https://www.erdosproblems.com/142) remains open. This edition focuses on three questions in the supplied roadmap. The earlier paper, full source audit and original six-file hashes are preserved in the [second edition archive](previous/Donahue-Erdos142-Frontiers-v2.zip). The earlier archive retains its own dated conclusions.

## Outcomes

1. **Angle 20.** For k = 4, 6, 10, 12 and g = k−1, the smallest size sₖ(N) of an inclusion-maximal k-term-progression-free set satisfies sₖ(N) ≤ g(N/g)^α, where α = logₖ₊₁(g). The coefficient g^(1−α) is optimal at this exponent across all positive lengths by equality at N=g. No exponent optimality or best asymptotic constant is claimed. The paper prints every leading support as a hexadecimal mask. The argument also gives exact rational-power inequalities for every length.
2. **Angles 17, 24, 26 and 27.** [Weighted transfer](audit/log.md) supplies the same adjacent pair on many centers of growing windows. The finite theorem takes an explicit endpoint comparison. Support counts, extremal sizes and periodic words share the windows. The upper logarithmic density consequence and analytic estimates are explained in the paper. The selected pair can depend on the prescribed sample sequence. This does not resolve the exact cutoff brackets, all-size counting asymptotic, or full adjacent-ratio limit.
3. **Angle 18.** [The twelve-deletion study](audit/angle18.md) examines 44-site sets near eight images of the 43-site Ergezer witness. At this depth there are exactly three intersecting pairs of neighborhoods. Their union contains 1,161,893,306,701,785,033,854,956,629,408 candidate sets. The search result implies any free 44-set in [212] would have to omit at least 13 seed sites and add at least 14 outsiders relative to each image. The unrestricted maximum remains undetermined.

## Formalization

| Source | Checked scope |
|---|---|
| [Radix.lean](Radix.lean) | General signed endpoint product, finite-table induction and forced size at k−1, with four- and six-term instances |
| [Higher.lean](Higher.lean) | Ten- and twelve-term instances importing Radix |
| [LogTransfer.lean](LogTransfer.lean) | Pointwise window selection, mass inequality and an unbounded sequence of successful sample indices |
| [Twelve.lean](Twelve.lean) | Seed validity, exceptional pairs, absence of triple overlap, transfer under the explicit hypothesis NormalizedExclusion |

The real exponent conversion and binomial counting argument are given in the paper. The C++ searches are separate computational checks. None is used as an input to the Lean kernel. Proof checking uses Lean 4.35.0 and Std with no Mathlib dependency.

## How to verify

From this directory with Python 3.10+ and the selected Lean toolchain available, run

~~~sh
python verify_package.py
python verify_digits.py
python audit/overlaps.py
python negative.py
python replay.py
lake build
~~~

The fresh proof replay compiles objects in a new temporary directory with one worker, invokes leanchecker and checks the dependencies of each listed theorem. The larger certificate file can take several minutes. The finite checker parses the published table, checks every support against the Lean instances and tests 704 pairs (k,N) independently by bitset intersections, including the largest tested N of 24,168. The negative control mutates a digit in a temporary copy and requires rejection at the designated check. For the two depth-12 algorithms see [their separate instructions](audit/angle18.md).

The optional SAT search is independent of proof checking. See [discovery.py](discovery.py). Different solver builds may find other valid leading supports. Failure of a bounded discovery search would leave the search question undecided. All actual support values are in [tables.json](tables.json).

For a concrete witness, import `build` from `verify_digits.py` and evaluate `build(6, 1000)` or another supported pair. The returned coordinates begin at zero. The 212-site study uses one-based coordinates.

The LaTeX file has an inline bibliography and all finite data. Build it with `tectonic main.tex`. Read [the evidence notes](evidence/README.md) for the distinction between a content digest, a timestamp, a signed authorship claim and an archival deposit.

## Attribution

This edition builds on the [collective Atlas](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9), the earlier local work on signed products, the [Ergezer witness](https://arxiv.org/abs/2606.04016) and the second edition. OpenAI Codex and collaborating agents performed the search, implementation, checks and drafting under the author's direction. The paper is unrefereed. No claim of worldwide priority is made. See [license terms](LICENSE).
