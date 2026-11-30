# Fixed-cardinality families of forbidden differences

For a finite set $S$ of positive integers, let $\beta_3(S)$ be the limiting maximum proportion of occupied sites in an interval avoiding every triple $(a,a+d,a+2d)$ with $d\in S$. Write $[M]=\{1,\ldots,M\}$ and $m_s(M)=\min_{S\subseteq[M],\ |S|=s}\beta_3(S)$. The fixed-cardinality question asks whether $[s]$ always minimizes this density. This auxiliary problem has a two-step counterexample. Erdős #142 asks about the unrestricted extremal function $r_k(N)$. [Erdős #142](https://www.erdosproblems.com/142)

## Smallest counterexample

**Derived · error · refuted.** The steps $\{1,3\}$ give density $4/7$, strictly less than the $2/3$ for $\{1,2\}$. If five occupied sites in a seven-site block avoid three consecutive ones, the two zero positions can only be $(2,5),(3,5),(3,6)$, numbering from 1. All three leave $1,4,7$ occupied. Thus each seven-site block has at most four occupied sites when both steps 1 and 3 are forbidden. The periodic word $0101011$ attains $4/7$. For steps 1 and 2, the upper bound follows from consecutive triples, and repeating $011$ attains it. Each singleton step has density $2/3$, by applying the step-one argument on residue classes, so cardinality two is the first failure.

## Census

**Computer-assisted · blindspot · verified.** Each row gives the exact minimum and number of minimizing families in the indicated ambient set. All minimizing families, encoded by bit masks, and the witnesses for all 512 families appear in [census.json](census.json). The entry for $s=0$ represents the empty family.

| $s$ | $m_s(8)$ | Count in $[8]$ | $m_s(9)$ | Count in $[9]$ | $\beta_3([s])$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 1 |
| 1 | 2/3 | 8 | 2/3 | 9 | 2/3 |
| 2 | 4/7 | 2 | 4/7 | 3 | 2/3 |
| 3 | 1/2 | 2 | 1/2 | 3 | 1/2 |
| 4 | 4/9 | 2 | 4/9 | 2 | 4/9 |
| 5 | 4/9 | 19 | 16/37 | 1 | 4/9 |
| 6 | 4/9 | 24 | 8/19 | 6 | 4/9 |
| 7 | 4/9 | 8 | 2/5 | 4 | 4/9 |
| 8 | 4/9 | 1 | 2/5 | 6 | 4/9 |
| 9 | — | — | 2/5 | 1 | 2/5 |

For two, three and four steps in $[9]$, the minimizing families are exactly the dilates of $\{1,3\},[3],[4]$, respectively, that fit. The only minimizing five-step family in $[9]$ is $\{1,2,3,4,9\}$. Its period-37 witness is **0001011000101100010110100011010001101**. For the larger proper subsets the full list is most easily read by specifying which steps to remove from $[9]$.

| Family size | Omit one of these sets from $[9]$ |
|---:|---|
| 6 | $\{5,6,8\},\ \{2,6,8\},\ \{2,5,8\},\ \{2,3,8\},\ \{4,5,6\},\ \{1,3,4\}$ |
| 7 | $\{4,6\},\ \{3,4\},\ \{1,4\},\ \{2,3\}$ |
| 8 | Any single step from 1 through 6 |

In $[9]$ the initial segments fail at sizes 2, 5, 6, 7 and 8. Every size-nine family in this ambient set is tautologically $[9]$. The values for five through nine steps give upper bounds on the corresponding unrestricted minima. A global equality claim at those sizes would require arguments outside this finite census.

Earlier work in this repository already contained all 256 exact densities on $[8]$, computed independently by Opus using Howard policy iteration, and the Codex minimal constraint families for reaching $4/9$. This run independently certifies the fixed-cardinality equality cases, explicitly compares all $[8]$ groups to Opus's exact table, and extends the minimizer census to $[9]$. Earlier formalization and tabulation of the contiguous-difference model belong to Raff and Zeilberger. No priority claim is made for the sparse family results. [Opus's original table](../../erdos142-opus-computation/cross_model_audit/results_constraint_cores_independent.json) · [Previous constraint-core analysis](../../erdos142-codex-computation/README.md) · [Raff and Zeilberger](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/szemeredi.pdf)

## Check of the general pair formula

**Computer-assisted · blindspot · verified on $[10]$.** The parent investigation proposed an exact formula for any unordered pair. Divide by the gcd. When neither normalized step is a multiple of 3, the formula gives $2/3$. Otherwise write $v$ for the normalized step divisible by 3 and $u$ for the other. For $u\equiv2\bmod3$, the prediction is $\lfloor2(u+v)/3\rfloor/(u+v)$. For $u\equiv1\bmod3$, it is $2(u+2v-1)/(3(u+2v))$.

All 45 pairs of distinct steps in $[10]$ agreed. This check used Opus's 28 exact values on $[8]$, a direct potential and periodic word for eight new primitive families, dilation, and the two-nonzero-residue construction modulo 3 for the remaining pairs. The eight new direct values are $(1,9):12/19$, $(2,9):7/11$, $(3,10):5/8$, $(4,9):7/11$, $(5,9):9/14$, $(7,9):16/25$, $(8,9):11/17$ and $(9,10):9/14$. The check tests the predictions on a finite domain. [Pair certificates](pair_certificates.json)

## Global three-step minimum

**Derived · blindspot · verified.** Over all three-element subsets of the positive integers, the minimum is $1/2$. Equality holds exactly for dilates of $\{1,2,3\}$. This uses the established three-speed Lonely Runner theorem, including its equality classification. [Kravitz, *Barely lonely runners and very lonely runners*, Corollary 5.3](https://escholarship.org/uc/item/3wx931fh)

For a rotation parameter $t$ and a step $d$, put $x=\|dt\|\in[0,1/2]$, the distance to the nearest integer. The three circle phases $0,dt,2dt$ have gaps $x,x,1-2x$. The shortest length of a closed arc covering them is $\ell(x)=\min(2x,1-x)$. A half-open arc of length $\ell(x)$ cannot contain all three, including in the equality case of diametrically opposite endpoints. For $L=\min_{d\in S}\ell(\|dt\|)>0$, the pullback of every translated half-open arc of length $L$ avoids the required triples. Averaging the translation over the circle gives expected occupation $LN$ on $[N]$, hence $\beta_3(S)\ge L$ for rational and irrational $t$ alike.

The three-speed theorem supplies $t$ with all $\|dt\|\ge1/4$, hence $L\ge1/2$. Except for dilates of $[3]$, the best minimum distance is strictly greater than $1/4$. Perturb $t$ slightly while preserving this strict inequality and avoiding the finitely many values where a phase is antipodal. Then $2x>1/2$ and $1-x>1/2$ for all three steps, so $L>1/2$. The published $\beta_3([3])=1/2$ and invariance under dilation give the remaining equality cases. Invariance follows by applying the original family independently on each residue class modulo the dilation.

## Four-step conditional classification

**Derived from a preprint · gap · conditional.** Using Yi, Gill and Bu's October 2026 classification of four-speed loneliness values, the global four-step minimum is $4/9$, attained only by dilates of $\{1,2,3,4\}$. The finite witness checks in this directory run independently of that paper. The global exhaustion relies on the authors' computer-assisted Theorem 1.1, whose external computation was not rerun here. [Yi, Gill and Bu, Theorem 1.1 and equation (2)](https://arxiv.org/html/2610.40694v1)

Write $\operatorname{ML}(S)=\max_t\min_{d\in S}\|dt\|$ and divide the steps by their gcd. For $\operatorname{ML}>2/9$, the circle argument gives $L\ge\min(2\operatorname{ML},1/2)>4/9$. The cited classification describes all primitive positive quadruples with $\operatorname{ML}<1/4$. Its first family $\{1,2,3,4k\}$ has $k/(4k+1)\le2/9$ exactly for $k=1,2$. In the second family $\{x,y,x+y,x+2y\}$, the formula $m/(4m+2)\le2/9$ means $m\le4$. Equation (2) gives $m\ge(x+y-2)/4$, hence $x+y\le18$. Evaluating the stated coprimality, congruence and formula tests leaves exactly $(x,y)=(1,3),(2,1),(3,1),(3,4),(4,1)$. The sporadic third family has $4/17>2/9$.

This gives six candidate families in total. The five below admit the indicated periodic words, each of density strictly greater than $4/9$. The remaining family $[4]$ has the published exact density $4/9$. The test suite reproduces the short parameter enumeration and checks every phase of every word.

| Family | Periodic word | Density |
|---|---|---:|
| $\{1,3,4,7\}$ | 00011000110101011 | 8/17 |
| $\{1,2,3,8\}$ | 00010110100011011 | 8/17 |
| $\{1,3,4,5\}$ | 00010110001101000110101011 | 6/13 |
| $\{3,4,7,11\}$ | 000001010111101 | 7/15 |
| $\{1,4,5,6\}$ | 00000011011011011 | 8/17 |

## Verification and provenance

Each family has a periodic lower witness. A nonminimizer's witness exceeds its group's minimum. A minimizer has an upper certificate, either directly or because it contains a dilate of a certified basis family with that bound. The upper certificate assigns an integer potential to every legal finite history and checks the inequality $h(v)-h(u)\ge qb-p$ at each edge emitting bit $b$. Its telescoping sum proves the limiting upper bound $p/q$. Witness search initially considers periods through 16, then calls the exact finite-state solver for unresolved families. The verifier checks every emitted proof regardless of how it was found. It verifies 19 ambient/cardinality groups, 512 periodic lower witnesses and 77 upper-bound certificates. The census proves each minimum and every tied family. For excluded families, only strict lower witnesses are required.

Run these commands from the repository root with Python 3.9 or later. They use only its standard library. Generation writes a deterministic LF-terminated JSON and then prints its SHA-256.

~~~text
python -B lab/astra_sparse/census.py verify
python -B lab/astra_sparse/pair_check.py verify
python -B lab/astra_sparse/test_sparse.py
python -B lab/astra_sparse/census.py generate
python -B lab/astra_sparse/pair_check.py generate
~~~

| Evidence file | SHA-256 with LF line endings |
|---|---|
| Canonical finite-range solver and verifier | c1c95374f12135125b506f10721e56b21b6a7fdfc21bcfa831ebf00a27892a90 |
| Opus's independent 256-family table | c533b7a437db6dc4cd959d164a0a5d18ddf8fe71ed8960be0be67b7382b40ffb |
| Generated census | 1bd555c33bd7df007907b49410cde05982825b60bfbf80ba70c7d57a2404910f |
| Additional pair certificates | d67f7cb3ae59f3fe543807ec8ed369a4d900cea07e9b293f489362b1a6aed389 |

The two input hashes match the repository's Git blobs after LF normalization. The existing Windows worktree's CRLF copy of the Opus table has raw hash d2fc6f155b21f8455ede6028e154a4d8486cf1517733d3d2b0ed273534155950. The tests check the canonical digests. [Finite-range solver and verifier](../../erdos142-codex-computation/finite_range.py) · [Independent Opus computation](../../erdos142-opus-computation/cross_model_audit/constraint_cores_independent.py)
