# The five-term density drops strictly at cutoff 25

**Computer-assisted theorem.** Let $f_{5,D}(n)$ be the largest size of a subset of $[1,n]$ without a five-term arithmetic progression of positive common difference at most $D$. For every nonnegative integer $n$,

$$8 f_{5,25}(n)\le 5n+42.$$

The additive constant 42 is the least possible for this inequality. The limiting density $\beta_5(D)=\lim_{n\to\infty} f_{5,D}(n)/n$ exists by subadditivity. A period-27 witness and the upper inequality give

$$5/9\le \beta_5(25)\le 5/8 < 16/25=\beta_5(24).$$

The decrease is at least $3/200$. The exact density at cutoff 25 and external priority for this upper bound remain open. [Preceding plateau and prior literature](k5-cutoff7.md)

## Proof of the upper bound

A binary word of length $n$ and weight $k$ has surplus $8k-5n$. Delete the prefix ending at the last minimum of the prefix surpluses, including the empty prefix in the minimum. Its surplus is at most zero. The suffix is admissible, and every nonempty prefix of the suffix has strictly positive surplus. An upper bound for the surplus of all suffixes with this property bounds the surplus of every original word.

Start with the empty word. Append a bit whenever the new surplus is positive. Appending a one must also avoid completing a progression. With new site $x$, it suffices to inspect occupied positions $x-d,x-2d,x-3d,x-4d$ for each $1\le d\le25$ such that $x-4d$ is in the word. Every new forbidden progression ends at $x$. The search therefore retains exactly the admissible words whose nonempty prefixes have positive surplus.

Two exhaustive traversals give the same three integers. They visit **1,017,956 words** including the empty word, reach a maximum surplus of **42**, and find the first empty level at **length 103**. No longer word can survive that level. Python stores complete words and extends them one bit at a time in breadth-first order. C++ stores an occupancy array, chooses the next occupied site by enumerating admissible trailing zero counts, and tests arithmetic progressions directly. Neither implementation merges histories. [Python bit enumeration](verify_k5_cutoff25.py) · [C++ gap enumeration](verify_k5_cutoff25.cpp)

At length 94 the following groups concatenate to an admissible 64-one word of surplus $8\cdot64-5\cdot94=42$. The Python verifier checks the construction against all possible starts and steps. Remove the spaces between groups.

```text
1111011110111101111 000000 1111011110111101111 000000 1111011110111101111 000000 1111011110111101111
```

## Lower bound and reproduction

Repeat `011001010111001101100110110` with period 27. Its 15 occupied residues have density 5/9. The checker tests every starting residue and every step from 1 through 27. The first forbidden step is 27, so the construction also gives a lower bound at cutoff 26. This test proves feasibility; a denser period or a much larger configuration may exist. The cyclic word with period 25 used on the preceding plateau fails at step 25.

The Python replay requires Python 3.10 or later. The second command compiles the independent C++17 checker.

```sh
python -B lab/atlas_review_20261130/verify_k5_cutoff25.py
g++ -O2 -std=c++17 lab/atlas_review_20261130/verify_k5_cutoff25.cpp -o verify-k5-cutoff25
./verify-k5-cutoff25
```
