# Exact five-term density for difference cutoffs 7 through 24

**Computer-assisted theorem.** Let $f_{5,D}(n)$ be the largest cardinality of a subset of $[1,n]$ avoiding $x,x+d,\ldots,x+4d$ for every $1\le d\le D$. For every integer $7\le D\le24$,

$$\lim_{n\to\infty} f_{5,D}(n)/n=16/25,\qquad 25 f_{5,D}(n)\le16n+96.$$

The additive constant 96 is best possible for each of these cutoffs. The two certificate programs use integer arithmetic. Lorenz and Stephanie Halbeisen established the cyclic 16-of-25 result in 2005. Priority of the cutoff-seven interval upper bound is unverified. [Raff and Zeilberger, finite-difference model](https://arxiv.org/abs/0907.2831) · [Avoiding arithmetic progressions in cyclic groups, including the 16-of-25 result](https://ems.press/content/serial-article-files/45272)

## Upper bound

Write a set as a binary word. Its surplus is 25 times its number of ones minus 16 times its length. Among prefixes of a given word, remove the **last** one with minimum surplus, including the empty prefix as a candidate. The removed prefix has surplus at most zero. The remaining suffix has strictly positive surplus at each nonempty prefix. Removing positions at the beginning preserves admissibility. An upper bound on the surplus of all such suffixes therefore bounds the surplus of the original word.

At cutoff 7 an appended one can finish a forbidden progression only if the previous word has a one at all four offsets $d,2d,3d,4d$ from the new position, for some $1\le d\le7$. The last 28 bits, padded on the left by zeros, determine all these tests. Appending a zero decreases the surplus by 16. Appending a one increases it by 9.

The Python checker starts at the empty history with surplus zero. For each history it propagates its greatest recorded surplus through all admissible extensions with positive new surplus. For a fixed history, a greater surplus allows every continuation available at a smaller surplus. On termination the checker reopens every allowed transition from the final labels and verifies the successor inequality. Induction on suffix length bounds every strictly positive-prefix path by its recorded label. There are 6,110 histories including the initial state, 6,174 final transitions, and maximum label 96. Thus $25 f_{5,7}(n)\le16n+96$. Increasing the cutoff preserves this upper bound.

The C++ checker instead jumps from each occupied site to the next and tests the intervening run of zeros. It closes 2,788 histories with 2,824 final inequalities and the same maximum surplus. [Python bit transitions](verify_k5_cutoff7.py) · [C++ gap transitions](../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp)

## Lower bound and finite sharpness

Repeat the word `1110110101111011110001001`. It occupies 16 of its 25 sites. Checking all 25 starts at each step from 1 through 24 finds zero five-term progressions. The first forbidden step is 25. Prefixes of the repeated word give lower limiting density 16/25 at every cutoff in the stated range. An elementary second construction uses the residues $a+5b$ with $0\le a,b\le3$. A step indivisible by 5 visits all five residue classes modulo 5. A nonzero multiple of 5 modulo 25 visits all five possible high digits in its column. Both possibilities meet a missing residue.

For the sharp finite constant take the 16 sites of $[1,19]$ other than 5, 10 and 15. Steps 1 through 4 visit all five residue classes modulo 5. A step of at least 5 does not fit in the interval. Hence the set has no five-term progression and its surplus is $25\cdot16-16\cdot19=96$.

## Correction and reproduction

Lean 4.35.0 proves the upper inequality for every cutoff at least 7 from the initial, successor and maximum inequalities of the finite history table. It also checks the 16-of-25 periodic word and proves that the 19-site word attains surplus 96 at every cutoff. The external enumerators supply the table inequalities. [Lean statements and proofs](FiveTermCutoffs.lean)

The archived Wave 7 log prints `best_lower=1/2 (P=2, first_ap=2)` at cutoff 7. Its proposed word `10` has occupied sites 0, 2, 4, 6 and 8. The 9/14 upper bound in that log remains valid and is weaker than 16/25. Both checkers reject this particular period-two word. [Historical run](../../neon4-dossier/tsotchke-bridge/results/beta5_D7_10_and_k4d22.txt)

From the repository root run the two checks below. The second requires a C++20 compiler with 128-bit integer support.

```sh
python -B lab/atlas_review_20261130/verify_k5_cutoff7.py
g++ -O2 -std=c++20 neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp -o k5-check
./k5-check --verify-k5-plateau
```

At cutoff 25 both period-25 constructions acquire a forbidden step. A separate certificate proves that the limiting density drops strictly below 16/25. [Cutoff-25 certificate](k5-cutoff25.md) Unrestricted Erdős #142 asks for a formula with the common difference allowed to grow with the interval. [Erdős Problem 142](https://www.erdosproblems.com/142)
