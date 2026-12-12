# Angle 17 · A unique period of 89 at the six-term cutoff

**Computer-assisted result, 11 December 2026.** For six-term progressions with positive difference at most 11, the maximum limiting density is **58/89**. The former interval [13/20, 15/23] is closed. The other three original ranges remain open. Erdős #142 asks for the unrestricted asymptotic formula and remains open.

[Working paper (PDF)](cutoff89.pdf) · [LaTeX](cutoff89.tex) · [Lean reduction](DFlow17.lean) · [Axioms](lean.txt)

For a binary word of length $n$, let $m$ count the ones. A word is legal at $(k,D)$ if there is no all-one progression of length $k$ and step $1$ through $D$. Write $f_{k,D}(n)$ for the largest legal weight and $\beta_k(D)$ for its limiting density. A periodic word must be legal across every join. All period caps below refer to periods admitted by the repeated word.

| $k$ | $D$ | Unrestricted density | What the calculation establishes |
|---|---|---|---|
| 3 | 85–90 | [17/91, 5/26] | [Maximum 17/91 through period 105](k34/README.md). At equality 1,092 labeled supports form one affine orbit. |
| 4 | 35–54 | [21/55, 5/13] | [Maximum 21/55 through period 73](k34/README.md). At equality 110 labeled supports form one affine orbit. |
| 5 | 25–26 | [5/9, 11/19] | [Maximum 5/9 through period 55](k5/README.md). The projection inequality also restricts correlations without a period cap. |
| 6 | 11 | **58/89** | Unique periodic maximizer up to translation. Sharp inequality $89m\le58n+464$. |
| 6 | 12 | $\le154/237$ | [Sharp inequality](k6d12/README.md) $237m\le154n+1272$. The exact limiting density remains open. |

The three pre-existing intervals are from the Atlas, bound AG21B8. The finite searches exclude improvements through the listed periods independently of the previous upper bounds. An improving period must be at least **106**, **74** or **56**, respectively. The [alignment argument](k34/README.md) further excludes periodic switching between three- or four-term optimal blocks, even with extra occupied sites.

## The witnesses

The period-89 word $W$ has 58 ones. Its infinite repetition passes all 979 cyclic start and step tests through 11. Every rotation contains a step-12 violation inside a single period.

```text
01110111101111011100000111110111101011011110111000101111010001110111101101011110111110000
```

The finite word $A$ has 58 ones in 81 positions. It attains equality in both six-term affine inequalities.

```text
111110111101111011110111100000011110111101111011110000001111011110111101111011111
```

## Why the search proves an all-length statement

Score a word by $89m-58n$. Any shortest violation of the upper bound has no negative prefix, since discarding one would increase the score. Only the last 55 bits can affect whether adding a one completes a forbidden progression. At positions $55+89j$, compare this suffix and the score with their values one period earlier. When both agree, deleting those 89 letters preserves legality and score. A shortest violation cannot reach such a leaf.

[The direct search](erase89.cpp) checks both legal nonnegative children at each node and fails on any unresolved path of length 594. It visits 144,923,597 nodes and finds eight removable loops. The [transcript](erase89.txt) gives all their positions and phases. The maximum score is 464 and the sole reduced peak is $A$. None of its 55-letter factors matches a rotation context, so it cannot arise by a final loop deletion. Averaging over phases of $W$ supplies the matching leading term at every length.

The search also marks every site where a rotation of $W$ could be inserted with unchanged context and nonnegative prefixes. Each reduced path has at most one marked site. Repeated deletions must therefore occur at that same site, with a unique rotation. The [proof](cutoff89.tex) gives the consequences.

- Every nonnegative word longer than 593 has a run of identical period-89 blocks with at most 144 letters before and 190 after.
- Every periodic optimizer is a translate of the repetition of $W$. For a cyclic word of positive deficit $\Delta=58n-89m$, deleting at most $511\Delta$ letters leaves at most $\Delta$ runs from that periodic orbit.
- For $n\ge237186$, $f_{6,11}(n+89)=f_{6,11}(n)+58$. This is a sufficient threshold.
- The step-12 test in the first traversal gives $101/155$. The separate [step-12 proof](k6d12/README.md) improves this to $154/237$.

[The independent graph check](verify_stability.cpp) uses bit masks and checkpoints at multiples of 89. It stores 1,589,903 suffixes and replays the transitions at each maximum height. Its [output](verify_stability.txt) records three self-loops, a directed acyclic graph after their removal, and at most one loop-bearing vertex along any path.

## Replay and verification boundary

From this directory, with Python 3, a C++20 compiler, Node.js and Lean 4.35.0 installed, run

```sh
python -B replay.py
lean -j1 DFlow17.lean
node k6d12/verify12.mjs
node k34/verify.mjs
node k5/period5.mjs
```

The Python driver compiles both six-term cutoff-11 checkers and compares their complete output with the two transcripts. [Five-term C++ instructions](k5/README.md) cover the additional periods 53–55 at step cutoff 25. [Three- and four-term instructions](k34/README.md) describe the rotation, orbit and switching checks. The verifiers embed their inputs. [SHA-256 digests](SHA256SUMS) cover the source files, transcripts, paper and notes.

Lean checks the unconditional construction, including the every-length lower estimate, the finite sharpness example and the deletion argument. The theorems `upper` and `density` take the explicit finite premise `TreeCheck`. The direct C++ enumeration supplies the mathematical check of this premise. Neither that enumeration nor the structural classification is a Lean kernel computation. The [axiom report](lean.txt) lists the standard Lean dependencies.

## Provenance

Alexander Stephen Donahue and the collaborative Erdős #142 project, with Codex-assisted search, formalization and independent checks. [Raff and Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html) developed the bounded-difference framework. Credit for the previous six-term bracket goes to the [Antigravity and Neon work](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9/lab/zig_dflow_frontier). The [prior periodic constructions](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lean/CutoffFrontierV021.lean) and [strict-prefix reduction](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lean/StrictPrefixReduction.lean) are preserved. The v0.24.3 roadmap identifies this task as angle 17. No peer review or global priority claim is implied.
