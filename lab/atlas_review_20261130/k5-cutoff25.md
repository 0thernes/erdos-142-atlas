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

**Boundary consequence (derived).** The longest possible common difference on 94 sites is \(\lfloor93/4\rfloor=23\). Thus the 64-site witness above avoids every five-term progression. Increasing the cutoff beyond 25 preserves the upper inequality by monotonicity and preserves this equality witness. Consequently 42 is the least additive constant for the specified slope \(5/8\) at each cutoff \(D\ge25\), and for the unrestricted function \(r_5(n)\). The known table also gives \(r_5(94)=64\). The limiting density at cutoff 26 lies in the same interval \([5/9,5/8]\) by monotonicity and the period-27 witness. [OEIS A003004](https://oeis.org/A003004)

Lorenz and Stephanie Halbeisen give the exact cyclic maximum of 15 at period 27 in their 2005 table on printed page 119. Their displayed set is $S=\{0,1,2,3,5,6,7,8,10,11,12,13,15,17,25\}$. The occupied residues of the word below are exactly $17S+17\pmod{27}$. Since 17 is a unit modulo 27, this is an affine copy of their construction. Repetition of that published construction already supplies the lower inequality for interval cutoffs 25 and 26. The positive-prefix proof above supplies the upper inequality and sharp boundary constant. [Halbeisen and Halbeisen, §2](https://ems.press/content/serial-article-files/45272)

Repeat `011001010111001101100110110` with period 27. Its 15 occupied residues have density 5/9. The checker tests every starting residue and every step from 1 through 27. The first forbidden step is 27, so the construction also gives a lower bound at cutoff 26. This test proves feasibility; a denser period or a much larger configuration may exist. The cyclic word with period 25 used on the preceding plateau fails at step 25.

The Python replay requires Python 3.10 or later. The second command compiles the independent C++17 checker.

Lean 4.35.0 proves the interval inequality for every cutoff at least 25 conditional on the surplus bound up to length 102 and the emptiness of the strict level at 103. The kernel also verifies the 15-of-27 periodic word and the unrestricted 94-site equality witness. Python and C++ check the two enumeration hypotheses. [Lean statements and proofs](FiveTermCutoffs.lean)

```sh
python -B lab/atlas_review_20261130/verify_k5_cutoff25.py
g++ -O2 -std=c++17 lab/atlas_review_20261130/verify_k5_cutoff25.cpp -o verify-k5-cutoff25
./verify-k5-cutoff25
```
