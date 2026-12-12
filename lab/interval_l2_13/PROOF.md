# An affine sum of squares at density 1/7

For every interval of length $N$,
$$
L_2(H_3(N))\ge L_2^+(H_3(N))\ge L_2^{\rm loc+}(H_3(N))\ge N/7 .
$$
Here the order-two Boolean moment matrix uses unions and sets moments containing a nonconstant arithmetic triple to zero. The plus condition requires nonnegative moments. The localized version additionally requires the order-one localizing matrix for $2-\sum_{i\in e} x_i$ to be positive semidefinite for every edge $e$. Consequently the limiting ordinary order-two density is at least $1/7$ by restriction and subadditivity. This bound concerns the relaxation. It gives no positive-density construction of progression-free sets.

## Starting point and change to the proof

The moment ansatz and the first Gram terms are the Atlas Q7 construction in [verify_q7_linear.py](https://github.com/0thernes/erdos-142-atlas/blob/b215cebcffe5a131b517e2074b07e4afdce244b9/lab/q7_linear_l2/verify_q7_linear.py), specialized to its $m=7$ negative control. In that control the pair residual has diagonal 136 and absolute off-diagonal row sum 212 on the rational extension. This rules out the diagonal-dominance test at those parameters. The argument below represents the same residual as a positive linear combination of translated squares. The earlier $1/10$ lower bound also has a Lean proof for the localized version in `lean/Lasserre2LocalizingH3.lean`.

## Moments and first Gram terms

Work on any finite set of rational sites. For a list $(a,b,c,d)$ of four sites, possibly repeated, let $A$ and $B$ count the forms that vanish among all permutations of $(1,1,-1,-1)$ and $(1,-1,2,-2)$, respectively, modulo simultaneous negation. This gives 3 forms for $A$ and 12 for $B$. For instance, $a+b=c+d$ contributes to $A$.

Use the unnormalized moments $u(S)$ equal to zero on supports containing an arithmetic triple. Otherwise use $4\cdot7^{4-|S|}$ for $|S|\le3$, and $4+2A+B$ for $|S|=4$. Thus $D=u(\varnothing)=9604$, the singleton moment is 1372, and the required probability normalization is $\mu=u/D$. All moments are nonnegative.

For each row $I$ of size at most two put $w_I=7^{2-|I|}$, and let $\delta_z$ denote a point mass at the rational coordinate $z$. Use five mutually orthogonal feature spaces. The scalar feature $w_I$ has weight 4. The next two features are
$$
2w_I\sum_{i\in I}\delta_i - \delta_{(a+b)/2},
\qquad 4w_I\sum_{i\in I}\delta_i-\delta_{2a-b}-\delta_{2b-a}
$$
with weights 2 and 1. All subtractions are omitted unless $I=(a,b)$ with $a<b$. The last two features have weight 1 and are zero except on pairs, where they are
$$
\delta_{b-a}+\delta_{(b-a)/2},\qquad \delta_{2a+b}+\delta_{a+2b}.
$$
Write $K$ for the resulting weighted Gram matrix and $R_{I,J}=u(I\cup J)-K_{I,J}$.

The empty row is matched by the scalar feature alone. Singleton diagonals give $196+2\cdot14^2+28^2=1372$, and distinct singleton products give 196. The singleton-pair product starts at 28, adds $2\cdot14\cdot2+28\cdot4=168$ on overlap and subtracts 28 on any completion of an arithmetic triple. Thus $R$ is supported entirely on pairs.

For $I=(a,b)$ and $J=(c,d)$ denote by $k$ their overlap size and by $m$ the count of vanishing forms among the 12 permutations of $(1,1,-2,0)$. The Gram product is
$$
K_{I,J}=4+24k-4m+2A+B.
$$
Indeed the direct point masses give $24k$. Endpoint versus midpoint or exterior completion gives the twelve negative terms. The equal-midpoint test and the two equal-gap tests give $2A$ (one gap orientation is impossible for increasing pairs). The four exterior-completion coincidences, four mixed-feature coincidences and the four doubled-gap forms give $B$, with the two negative gap ratios impossible. These equalities count forms with their multiplicities even when sites repeat. Hence
$$
R_{I,J}=
\begin{cases}
144-2A-B & k=2,\\
-20\,{\bf 1}_{m>0}-2A-B & k=1,\\
4(m-1)-2A-B & k=0,\ m>0,\\
0 & k=0,\ m=0 .
\end{cases}
$$
For $k=1$, a triple contributes twice to $m$ because of the repeated point.

## A finite certificate on the rational affine group

Identify $(a,b)$ with the increasing affine map $s:z\mapsto a+(b-a)z$. Let $G$ be all such maps over the rationals, written $(x,t)$ with positive slope $t$. Multiplication is composition. The matrix is invariant under left translation, so $R_{s,t}=r(s^{-1}t)$, with $r$ the row at the identity $E=(0,1)$. Symmetry gives $r(g)=r(g^{-1})$. Reflection about $1/2$ gives $r(g)=r(\rho g)$ for the automorphism $\rho(x,t)=(1-x-t,t)$.

To find the support, fix the first pair to $(0,1)$ and write the second as $(x,y)$ with $x<y$. A nonzero residual needs one of four overlap lines or twelve arithmetic-progression lines, and a second distinct such line or a vanishing $A$ or $B$ form. This follows in each case of the displayed residual formula. The lines in these four families are distinct after normalization, discarding impossible orientations. The exact checker intersects the first 16 lines with all four families, skipping parallel lines and non-increasing pairs. The resulting 53 distinct shifts $(x,y-x)$, including $E$, have 16 orbits under inversion and $\rho$.

For a finitely supported real function $v$ on $G$, define $C(g)=\sum_{s\in G}v(s)v(sg)$. Each row of the certificate consists of $(w,a,b,c,g,h)$ with $w>0$. Form the square sum
$$
T(v)=\sum_{\rm rows}w\sum_{s\in G}
\big(a v(s)+b v(sg)+c v(sh)\big)^2.
$$
All sums are finite for the given $v$. The coefficient of $C(E)$ per row is $w(a^2+b^2+c^2)$ and the cross terms are $2wab C(g)+2wac C(h)+2wbc C(g^{-1}h)$. In particular $C(g^{-1})=C(g)$ by reindexing. Average $T(v)$ with $T(v\circ\rho)$ to make the resulting coefficients constant on reflection orbits after this inversion symmetry.

The 13 integer-weight rows in the companion checker are a complete witness. For each of the 16 orbits $O$ the sum of the expanded coefficients belonging to $O$ equals $6|O|r(g)$ for any $g\in O$. Every expansion term lies in one of those orbits. The factor 6 clears rational coefficients. It follows that
$$
\frac{T(v)+T(v\circ\rho)}2
=6\sum_{g\in G} r(g)C(g)=6\sum_{s,t\in G}v(s)R_{s,t}v(t)\ge0.
$$
Extending a vector on the interval pairs by zero proves the required finite positive semidefiniteness, with no boundary assumption. Adding the first Gram terms completes the moment proof.

## Localizing matrices

Put $p=1/7$, $\sigma^2=p(1-p)$, $z_i=x_i-p$, $h=2-\sum_{a\in e}x_a$, and use normalized moments. In the basis $1,z_i$ the constant block of the localizing matrix is $2-3p$, and the cross block is $-\sigma^2{\bf1}_e$. Divide the singleton block by $\sigma^2$. Its diagonals equal $2-3p-(1-2p){\bf1}_{i\in e}\ge 1-p$, since $z_i^2=(1-2p)z_i+\sigma^2$. For $i\ne j$ the entries are $p^3/\sigma^2$ times the number of $a\in e$ forming a nonconstant arithmetic triple with $i,j$. This uses the zero third centered moment away from triples and $-p^3$ on triples. A fixed pair $i,a$ has at most three completions, bounding each absolute off-diagonal row sum by $9p^3/\sigma^2$. The Schur correction costs at most $3\sigma^2/(2-3p)$ in total absolute row sum. The remaining normalized diagonal-dominance margin is at least
$$
1-p-\frac{9p^3}{\sigma^2}-\frac{3\sigma^2}{2-3p}
=\frac67-\frac9{42}-\frac{18}{77}=\frac9{22}>0 .
$$
Each edge localizer is therefore positive definite.

## Perturbation above 1/7

The [paper](interval.pdf) gives a positive margin from the second and fourth squares. After perturbation, [the exact arithmetic](verify_perturbation.py) gives density 384/2687 with an absolute change in each residual row of 28302337/84934656, strictly below the margin of 1/3.

## Verification scope

The Python checker uses only exact integers and rational numbers, verifies every orbit coefficient and rejects a missing square. Its separate 17-site check compares all 23,716 entries and serves only as a regression test. The Lean file checks the finite line census, coverage of the square terms, the numerical coefficient identities and the arithmetic margin. The proof above supplies the reduction to finite checks, the group argument and the localizing argument. A full all-$N$ Lean theorem is not claimed. Historical priority is unverified.
