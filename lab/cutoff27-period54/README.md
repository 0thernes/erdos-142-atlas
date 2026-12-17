# Exact four-term avoidance on the 54-cycle

[Paper](kernel/Cycle54.pdf) · [LaTeX](kernel/Cycle54.tex) · [Kernel proof](kernel/Cycle54Boundary.lean) · [Reproduction](kernel/README.md)

For positive integer steps at most $D$, a cyclic word on 54 sites can occupy **22** sites at $D=26$, **18** at each $27 \le D \le 53$, and **zero** at $D \ge 54$. A step may revisit a site. The step 27 excludes each opposite pair. The step 54 returns immediately to the starting site.

Lean verifies all three cases. The upper bound of 18 completes the earlier three-coset argument below. Its three remaining rooted cases are now excluded by checked RUP traces. The earlier independent searches and the elementary upper bound of 21 are retained for comparison. These statements concern one period. They do not determine the optimum over all periods or the interval asymptotic.

## The original three-coset bound of 21

For each $r\in\{0,1,2\}$ restrict the support to $r+3t$, with $t\in\mathbb Z/18\mathbb Z$. Four occupied terms at step $e$ in this restriction lift to four occupied terms at step $3e$ in the original word. Thus each restriction avoids the nine steps $1\le e\le9$. At $e=9$ the progression visits two distinct sites twice. Both sites occupied would still give a forbidden progression in the integer lift.

**Computer-assisted finite lemma.** The largest admissible support on these 18 sites has size seven. The residues $9,10,12,13,15,16,17$ give a witness. Every one of the $\binom{18}{8}=43{,}758$ eight-site subsets contains a forbidden progression. Every larger set contains an eight-site subset. Adding the bounds over the three disjoint residue classes gives $7+7+7=21$. Additional steps between the residue classes can impose further restrictions.

The period-35 lower witness gives $2/5$ globally and the available upper certificate gives $11/27$ at cutoff 27. Neither endpoint changes in this argument. [Four-term cutoff search](../cutoff27-period35/README.md)

## Exact maximum at period 54

The word `111011011000011011000001010000100100101000000000000100` occupies 18 sites and avoids every required step. The native solver exhausts the threshold 19 in 2,594,451 nodes. To reproduce both native results:

~~~sh
g++ -std=c++20 -O3 lab/cutoff22-lower/period_search.cpp -o period_search
./period_search 54 27 18 4144
./period_search 54 27 19 2594452
~~~

An independent Python enumeration also excludes 19. A 19-site support must have a seven-site class. Translation places it first, and rotation within that class preserves legality. The other two classes have ordered sizes (5,7), (6,6) or (7,5). For each possible pair of first and second supports, a bit set indexes all legal third supports of the required weight. Each progression that meets all three classes eliminates the third supports completing it. No candidate survives any of the 88,452 pairs. Larger supports would contain a 19-site subset. Run `python -B lab/cutoff27-period54/verify_period54.py` to check the upper bound and the explicit lower witness. [Independent finite enumeration](verify_period54.py)

## Equality cases on 18 sites

**Proof-checked.** Every legal seven-site support on the 18-cycle is an affine image of exactly one of the following three supports. They share the six sites $0,1,2,4,5,7$ and have seventh site $8$, $12$ or $15$. Each affine image sends $x$ to $ux+v$ modulo 18, with $u$ one of $1,5,7,11,13,17$ and $0\le v<18$. The 108 images of each representative are distinct, the three families are disjoint, and every listed mask has weight seven and avoids all nine positive steps through nine. Lean proves the classification by inspecting orientations of the nine opposite pairs. At least seven pairs must be occupied, so at most two may be empty. The result uses direct kernel reduction. Historical priority is unverified. [Classification and axiom queries](../../lean/VerifyFiniteAxioms.lean) · [Proof](../../lean/Cutoff27Period54.lean)

A hypothetical 19-site support at period 54 must have one seven-site class. The Lean theorem `period54_counterexample_class` places that class in one of these three families. Reading a progression in reverse exchanges steps $d$ and $54-d$. Consequently the entire family of legal period-54 supports is identical at every cutoff from 27 through 53. Lean proves this equivalence and verifies the explicit 18-site witness through cutoff 53.

**Computer-assisted.** The optional affine search selects three first-class representatives. The map $x\mapsto ux+3v$ on the full cycle realizes their local changes of coordinates and preserves the forbidden progressions. The remaining ordered class sizes still cover $(5,7),(6,6),(7,5)$. This search excludes all 19-site supports in 14,742 pairs, one sixth of the translation-only search's 88,452. Both executions return the exact maximum of 18. The interactions between distinct classes in this last exclusion are checked by Python. Run `python -B lab/cutoff27-period54/verify_period54.py --affine` to reproduce it.

## Independent checks

- The standard-library enumeration directly tests the modular progression definition on every eight-site subset and on the seven-site witness. Run `python -B lab/cutoff27-period54/verify.py` from the repository root.
- A separate encoding gives each distinct modular progression support a negative clause, including the folded two-site supports. A totalizer requests at least eight occupied positions. The deposited DIMACS formula has 94 variables and 371 clauses. Glucose produced a DRUP refutation. Both drat-trim and the CakeML LRAT checker accepted it. The empty-proof control failed to derive the empty clause. [Formula](cyclic18.cnf) · [DRUP](cyclic18.drup) · [LRAT](cyclic18.lrat) · [Hashes and verdicts](receipt.json)
- The Lean proof states the cyclic legality and derives the cardinality cap. It encodes the 18-site subproblem using rotations of a bit vector and proves the lift through all three residue classes. [Lean source](../../lean/Cutoff27Period54.lean)

To reproduce the certificate in a fresh output directory, use Python with `python-sat==1.9.dev25`, then run the two external checkers. A successful CakeML replay prints the full verdict `s VERIFIED UNSAT`.

~~~sh
python -B lab/cutoff27-period54/verify.py --generate /tmp/cyclic18
drat-trim /tmp/cyclic18/cyclic18.cnf /tmp/cyclic18/cyclic18.drup -L /tmp/cyclic18/cyclic18.lrat
cake_lpr /tmp/cyclic18/cyclic18.cnf /tmp/cyclic18/cyclic18.lrat
~~~
