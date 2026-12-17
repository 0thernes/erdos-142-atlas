# Item 12 · Fourier mixtures for progression-free sets

**17 December 2026.** The [subsequent Lean development](https://github.com/0thernes/erdos-142-atlas/tree/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/omni_unconditional_lasserre/UnconditionalLasserre) covers the all-order barrier for its specific Fourier law. The [exact-size follow-up](../sharp_copies/README.md) explains the comparison and kernel inputs. Its combination with the rejection argument remains a written proof. The status below records the original draft.

[Research draft](FourierLasserre.pdf) · [LaTeX source](FourierLasserre.tex) · [Exact test output](check_fourier.txt) · [Lean axiom output](axioms.txt)

**Status on December 11, 2026 — paper-only.** The draft argues for the linear side of the order-three question and gives a bound for every order. Independent expert review, priority and an end-to-end Lean proof are outstanding. Erdős #142 remains open.

For the Boolean union moment matrix indexed by subsets of size at most $r$, with moments through degree $2r$ and zeros on supports containing edges, the proposed result is

$$
N\exp(-O(r\log(2r)))\le L_r^+(H_k(N))\le L_r(H_k(N))\le N
\qquad(r\ge1,\ k\ge3).
$$

The plus sign imposes entrywise nonnegativity. No cardinality equation is imposed. The draft derives the edge-localizing inequalities by taking a witness two levels higher. Its explicit $c_3$ is about $2.54\times10^{-109}$. This small constant matters for the asymptotic question because it is independent of $N$. The bound concerns a relaxation. It does not construct a positive-density progression-free set.

## The proof to audit

1. Begin with independent Boolean variables conditional on a random trigonometric profile. Average their moments, then zero every moment containing a progression.
2. In the unmasked quadratic form, expand over **every** subset $H$ of the row intersection. This bounds squared Fourier sums with $s=|H|$ labels fixed. Lagrange interpolation separates the row sizes. Random phases isolate ordered Fourier sums even at repeated frequencies.
3. A forbidden triple in a pair of active rows needs an exclusive label from each side. A crossing equation therefore has just one free label on at least one side. Character orthogonality puts that label among the fixed ones. Cauchy–Schwarz then saves $\sqrt p$ after cancelling the overlap cost $p^{-s}$.
4. A finite mixture of random walks controls all other frequency shifts. Cancelling dependent sublists by toggling the earliest dependent index bounds the number of terms independently of the field size. The resulting masked quadratic form is at least half the unmasked form on active rows.

The source baseline is the [Atlas at b215ceb](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9/lean). Compare the order-two interval theorem in `Lasserre2LinearBarrier10.lean`, the order-three interval construction in `Lasserre3BarrierH3.lean` and the separate characteristic-three result in `Lasserre3CapSetLinearBarrier.lean`. The roadmap and interactive verification lab identify the interval diagonal as open at their snapshot. This draft uses a different witness from the truncated Bernoulli family.

## Verification boundary

| File | Kernel-checked content |
|---|---|
| [Crossing.lean](Crossing.lean) | Exclusive labels, three-slot case split and the no-wrap interval calculation |
| [Frequency.lean](Frequency.lean) | Existence of one probability law dominating the outputs of a finite list of random maps, including the expectation inequality |
| [Overlap.lean](Overlap.lean) | Exact finite Gram expansion over all subsets of an intersection |
| [SliceParseval.lean](SliceParseval.lean) | Normalized Parseval identity given the character hypotheses, distinct keys, nonzero slopes and unit phases |
| [Absorption.lean](Absorption.lean) | Integer Cauchy–Schwarz, error absorption, and Atlas feasibility **conditional** on the expansion and its bounds |

To close the formal gap, instantiate the frequency maps and character, formalize the random profile, extract the Fourier coefficients at every degree, verify the signed list cancellation and assemble the estimates into `LasserreMask.Expansion` uniformly in $N$. No theorem in these modules assumes the truth of Erdős #142. They are separate from the repositories’ historical release counts.

## Replay

Run from this directory with Python 3.10 or newer and no additional Python packages.

```sh
python -B replay.py
```

The exact example uses $r=3$, $N=6$, modulus 13 and a uniform mixture over 216 subspaces. This is the alternative finite law described in the paper. Its test parameter $p=1/16$ is **not** the universal choice. Both the masked block and twice the masked block minus the baseline have 36 positive leading principal minors. The test also checks 2,555 overlap cases, including 1,259 with repeated labels between the free parts, plus 660 sign-reversing pairs. At $p=1/2$ the masked block has a negative thirteenth leading minor.

For the five Lean files, use Lean 4.35.0 and a built Mathlib 4.35.0 checkout (tested at `56a005855ea17e0b0958f73ec801ae140b0a1679`). Supply the Atlas root even when running from the Dossier. The replay pins the SHA-256 of its `lean/LasserreUniversalBarrier.lean` dependency. Use a direct path to the toolchain executable. The replay builds the dependency in a temporary directory and compares the declarations with [axioms.txt](axioms.txt).

```sh
python -B replay.py --lean /path/to/lean-4.35.0/bin/lean --atlas /path/to/erdos-142-atlas --packages /path/to/project/.lake/packages
tectonic FourierLasserre.tex
```

The [paper](FourierLasserre.tex) gives references and attribution to the collaborative project and the AI-assisted analysis. See also [Kleinberg and Hopkins, Harvard CMSA 2017](https://cmsa.fas.harvard.edu/event/workshop-on-algebraic-methods-in-combinatorics/) for prior work on cap-set-derived refutation problems. The relation between their systems and this optimization model has not been established.
