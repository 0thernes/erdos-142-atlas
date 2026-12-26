# Polynomial-mask sparse-carry barrier via finite-field matrix rank

Analytic extension of the sparse linear-mask barrier Dot-4c-SparseCarryLinearMasks-2026-12-25, manifest 4e5918d10c62732c205502751516cfcfefafa73b494f29089e30a60a98c05d43. Genuinely nonlinear polynomial scores allowed. No universal 4c lower bound.

## Model

Let B≥2,d≥2. In the base-B digit cube [0,B-1]^d take a disjoint collection of full integer-coordinate boxes C, every consecutive side of length ≥L. Fix prime p and m polynomials F_1,...,F_m over F_p in d digit coordinates, each of total degree ≤Delta. For every box C choose arbitrary allowed label subset J_C of F_p^m; retain exactly

 S intersect C = {x in C: (F_1(x),...,F_m(x)) in J_C}.

Scores are evaluated modulo p. Assume all proper integer APs in S have at most s negative internal carries c_i=-1, using x_i+z_i-2y_i=B c_(i+1)-c_i with c_0=c_d=0. Let H=floor(L/p)>5, and let n=d-1.

## Relative trim and quotient

Trim two integer values from both ends of every box side; for B odd exclude the leftover unpaired digit B-1. Each full residue-vector class modulo p is entirely retained or rejected according to its label. Each coordinate residue originally has at least H entries, and at most five removed, so the trimmed selected set T satisfies |T|≥(1-5/H)^d |S|. This does not assume the selected set had unmasked interior.

Pair digits u,u+h, h=floor(B/2), for 0≤u<h. Fix paired-digit index for first n coordinates and exact last digit. There are at most h^n B quotient fibers. In each fiber a point is X(b)=X0+h b, where b is binary in first n coordinates and b_(d-1)=0; X0 includes the fixed final digit. For another point Y=X(b'), set c_(i+1)=-(b'_i-b_i), c_0=c_d=0. Define linear map A by (Ab)_i=(2h-B)b_i+b_(i-1), b_(-1)=0. Then Z=X(b)+A(b'-b) satisfies the actual integer midpoint relation and moves X by at most two in each digit. Therefore Z remains in X's full box. If all F labels of Z equal those of X, Z belongs to S. For b!=b' this AP is proper. Its negative carries count equals the count of lower-to-upper flips, and the reversed orientation has opposite sign count.

## Polynomial kernel

Within a quotient fiber, partition further by Hamming weight (n+1=d possible weights). In each class, greedily select a subset W with pairwise Hamming distance >2s, by selecting one point and removing its entire radius 2s ball. This yields |W|≥ class size / V(n,min(2s,n)), where V(n,k)=sum_{j=0}^k binom(n,j). Both sign counts on each distinct ordered pair of W equal half its Hamming distance, hence >s. Thus the AP completion Z cannot match the label F(X); otherwise all three points in S would contradict the assumption.

Over F_p define for all bit variables b,b':

 K(b,b') = product_{r=1}^m [1 - (F_r(X(b)+A(b'-b)) - F_r(X(b)))^(p-1)].

Fermat's little theorem implies K=1 exactly when labels match, zero otherwise. On W x W the diagonal equals one (b'=b gives Z=X), and all off-diagonal entries equal zero by the previous argument. Hence this matrix has rank |W|.

Every factor uses affine substitution into degree≤Delta polynomials; total degree of K is ≤D=Delta*m*(p-1). Reduce all bit powers b_i^j to b_i for j≥1 (similarly b'), preserving evaluations on binary tuples and never increasing degree. Every surviving monomial splits into a b monomial times a b' monomial. Either its b-degree or b'-degree is ≤floor(D/2). Assign each monomial to one such low-degree side; group terms by the low-side monomial. Each group yields a rank-at-most-one matrix on W x W, hence

 |W| ≤ 2 V(n,min(floor(D/2),n)).

Grouping all monomials by their b part alone also gives |W|≤V(n,min(D,n)), and trivial |W|≤2^n. Write R(n,D)=min(2^n,V(n,min(D,n)),2 V(n,min(floor(D/2),n))).

Consequently every quotient fiber of T has at most d * V(n,min(2s,n)) * R(n,D) points. Combining with the number of fibers proves the explicit finite inequality

 |S|/B^d ≤ (1-5/floor(L/p))^(-d) * 2^(-n) * d * V(n,min(2s,n)) * R(n,D).

No assumption on labels allowed in each box, nor that scores are separable across coordinates. Score polys may contain arbitrary cross-coordinate terms. They are common across boxes; allowed label sets may vary by box.

## Asymptotic complexity threshold

If d→infinity, s=o(d), L/p->infinity, and D=o(d), all non-exponential factors are 2^{o(d)}. Thus a sparse-negative-carry family of this form has exponential density rate ≤1/2, even with genuinely nonlinear polynomial masks.

More generally suppose limsup D/d≤alpha in [0,1]. With binary entropy H2(t)=-t log2 t-(1-t) log2(1-t), H2(0)=H2(1)=0, the elementary binomial bound V(n,k)≤2^{n H2(k/n)} for k≤n/2 gives limsup (|S|/B^d)^(1/d) ≤ 2^{-1+H2(alpha/2)} (if alpha=1 use trivial 1). Hence for a uniform rate lambda>1/2, a necessary degree-budget condition is H2(alpha/2)≥1+log2(lambda). In particular a rate strictly above .580518527690 requires alpha above approximately .06855697, and lambda>1/sqrt(2) requires alpha>.22005572. The exact entropy condition is authoritative; decimals are orientation only.

For the sparse checksum construction these are necessary architectural budgets, not sufficient mechanisms. They do not imply that increasing degree or prime field will construct a high-rate family. If scores are not polynomial, p is so large that L/p does not diverge, boxes are thin or overlapping, scores vary by box, or s is linear, the assertions are not claimed.

## Controls

verify.py tests exact modular completion, group weight/distance sign relation, finite-field identity matrices produced by label exclusion on selected subcodes, and low-degree rank bounds on sampled quadratic/cubic cross-coordinate scores. No search result is used as an asymptotic proof.
