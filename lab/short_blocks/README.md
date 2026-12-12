# Tracking finite progression-free maxima with complete dyadic blocks

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington · [0thernes](https://github.com/0thernes)

[Three-page paper](ShortBlocks.pdf) · [TeX source](ShortBlocks.tex) · [Uniform bounds](ShortPrefix.lean) · [Doubling criterion](ShortLimit.lean) · [Finite checks](finite.txt) · [Core replay](axioms.txt) · [Full replay](limit-axioms.txt) · [Identifiers](IDENTIFIERS.md)

**Study v1.1.0 · 12 December 2026 · AI-assisted preprint, unrefereed.** [Erdős #142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the finite maximum. That question remains open. The results here concern the cost of keeping the same set as the interval grows. Priority is unverified.

## One choice for all lengths

**SB1 · gap · proof-checked.** Write $r_k(N)$ for the largest size of a subset of $[0,N)$ without a positive-step arithmetic progression of length $k$. For any integers $k\ge5$, $n\ge3$ with $2(n+2)\le(k-1)(n-2)$, there is a single infinite $k$-free set $A$ with

$$
2 r_k(N) \le n |A\cap[0,N)| \qquad (N\ge1).
$$

| Minimum $k$ | $n$ | Fraction retained at every length | Lean declaration in ShortBlocks |
| ---: | ---: | ---: | --- |
| 5 | 6 | 1/3 | `thirds` |
| 6 | 5 | 2/5 | `two_fifths` |
| 7 | 4 | 1/2 | `half` |
| 11 | 3 | 2/3 | `two_thirds` |

Use the largest applicable fraction. For example, $k=7$ permits the half bound. The [earlier prime bound](https://github.com/0thernes/erdos-142-atlas/tree/uniform-prefix-v1.0.0/lab/uniform_prefix) gives no positive fraction at that length and is stronger for sufficiently large $k$. The constructions may use different sets.

Take the first four integers starting at zero. For $w=1,2,4,\ldots$ add a translated optimum of length $4w$ at $2nw$. Leave all other sites empty. No permitted step can enter an occupied block from before its gap. To see why cutting a block cannot cost too much, take any two lengths summing to $4w$. One has length at least $2w$. Remove that piece and charge it to the previous optimizer. Repeating this comparison controls even a cut where almost all the points lie in the unseen tail.

## What equality would tell us

**SB2 · gap · proof-checked.** Take a row of the table and set $L_j=4\cdot 2^j$ and $M_j=2n\cdot 2^j$. For this set the fraction at $M_j$ converges to $2/n$ if and only if $r_k(2L_j)/r_k(L_j)$ converges to 2. The [two-sided estimate](ShortDefect.lean) and [integer formulation of convergence](ShortLimit.lean) prove the equivalence. Neither convergence is assumed to hold.

**SB3 · gap · proof-checked.** The lower limit over all prefix lengths is exactly $2/n$. Every set with the same prescribed empty gaps has lower limit at most $2/n$. [Corollary 4 in Lean](ExactLimit.lean) now uses Mathlib's sphere bound and the real lower limit. The common estimate is stronger than a separate upper bound for each set. For each integer $t\ge1$, there are arbitrarily large indices $j$ for which **all** $k$-free competitors $B$ respecting these gaps satisfy $tnB(M_j)\le (2t+1)r_k(M_j)$. The same index works for the whole family. The best unrestricted fraction remains unknown here. The case $k=3$ in [Atlas issue 8](https://github.com/0thernes/erdos-142-atlas/issues/8) is outside these parameters.

## Reproduction

Run in this directory with Python 3.10 or later and Lean 4.35.0 with leanchecker. Tectonic is optional for typesetting. Verify the recorded files before recompiling the PDF, whose metadata may vary.

~~~sh
sha256sum -c SHA256SUMS
python -B replay.py
~~~

This command checks the seven core modules, including the uniform bounds and convergence criterion. To include the exact lower limit, use [Mathlib revision 56a0058](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) with its pinned dependencies. Run the cache command in that Mathlib checkout and the remaining commands in this directory.

~~~sh
lake exe cache get Mathlib.Combinatorics.Additive.AP.Three.Behrend Mathlib.Analysis.SpecificLimits.Normed Mathlib.Tactic.Linarith
python -B replay.py --mathlib /path/to/mathlib4
tectonic ShortBlocks.tex
~~~

The full run adds four modules. [GapFamily](GapFamily.lean) bounds every competitor by the selected count plus the fixed initial allowance. [TailNat](TailNat.lean) turns growth into an integer inequality at common lengths. [ShortSphere](ShortSphere.lean) adapts the [dyadic split study's sphere proof](https://github.com/0thernes/erdos-142-atlas/blob/4d222118a84de7e2393943112eda7f5bb1ea26d1/lab/dyadic_splits/Blocks.lean) and connects the three-term maximum to the Boolean model. [ExactLimit](ExactLimit.lean) discharges the growth hypothesis and proves both real lower-limit statements. The original [v1.0.0 snapshot](https://github.com/0thernes/erdos-142-atlas/tree/short-blocks-v1.0.0/lab/short_blocks) has the written argument and the seven core modules.

The replay compares a fresh enumeration to [the recorded output](finite.txt), compiles the selected modules in a temporary directory with warnings as errors, rechecks the modules with leanchecker and compares all printed axiom reports. [Growth](Growth.lean) and [Blocks](Blocks.lean) are reused from [the tagged uniform prefix study](https://github.com/0thernes/erdos-142-atlas/tree/uniform-prefix-v1.0.0/lab/uniform_prefix). [ShortBlocks](ShortBlocks.lean) separates the shells, [ShortSum](ShortSum.lean) proves the complementary split inequality, and [ShortPrefix](ShortPrefix.lean) proves freeness, unbounded counts and the simultaneous guarantee using a selected optimizer at each scale.

[Independent finite controls](check.py) enumerate all subsets up to length 17 and find every optimum up to length 32 by pruning. Across all four minimal parameter pairs they check 20,688 choices of four successive optimizers and 3,495,232 prefix comparisons. Above length 32 the comparison uses subadditive upper bounds. At $k=11$ and $N=6$ the ratio is exactly $4/6$, so a proposed guarantee of $3/4$ fails for this construction.
