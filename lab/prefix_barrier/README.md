# A sharp two-band limit for five-term progressions

**Research edition 1.1.0 · 17 December 2026 · proof-checked upper bound**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Theorem](Barrier.lean) · [Definition of the test](Transfer.lean) · [Atlas question 11](https://github.com/0thernes/erdos-142-atlas/issues/11)

**Can correlations between prefixes allow density above three fifths in the limit?** No. Take the digit intervals $[L,U)$ and $[H,V)$ with $2U\le q\le 2H$ in radix $q$. Require that every equal-weight five-term progression at every depth has affine digits after doubling. Weight counts high digits. Then

$$5((U-L)+(V-H))\le 3q+100.$$

The previous construction with $q=15s$ and odd $s$ attains $3/5$. Dividing the finite bound by $5q$ gives the matching limsup. The limiting argument is in the paper. The Lean target is the finite upper bound. The additive 20 is a rounding allowance whose optimality is unknown. This test excludes alphabets with three bands and does not bound the density of arbitrary progression-free sets.

## Why a single progression suffices

[Fourteen paths](Patterns.lean) give circular rows with both signs of endpoint excess. [Digit coordinates](Digits.lean) realize them with integer starts and steps. [Balancing](Balance.lean) pairs rows with their reversals, cancels the two excesses, then equalizes the even and odd columns. At least one winding tuple has a nonzero second difference.

[Transfer](Transfer.lean) uses the row starts and steps as successive digits of two integers. The lower places contribute a carry between zero and four. Reserving four cells on the right of each band preserves every label. One extra leading place absorbs the final carry. If all doubled digits were affine, division by the radix one place at a time would force every winding tuple to be affine.

## Replay

Use Python 3.9 or later and elan with Lean 4.35.0. From this directory run

~~~sh
python -B replay.py
~~~

The script rebuilds seven modules in an empty temporary directory, checks the reported dependencies, invokes leanchecker and runs the exact vertex tests on the table in the paper. The vertex checks need only Python and can also run separately with `python check_geometry.py paper.tex`. They cover 107 vertex tests and 960 plus 1,536 choices of failed inequalities. The kernel proof has no external solver input.

The [earlier paper and implementation](../scale_stability/README.md) supply the matching construction. The [uniform estimate](../five_uniform/README.md) gives its consequence for the interval maximum. Erdős #142 remains open. Neither preprint is peer reviewed.
