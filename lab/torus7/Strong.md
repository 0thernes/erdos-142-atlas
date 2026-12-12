# The 18, 19, 19 obstruction

**Computer-assisted.** All 89 representatives passed the search. It reached depth seven and performed 153,963 final peeling tests, none successful. This improves the [first three-fibre estimate](Fibres.md) from $166/441$ to $163/441$. See the [run transcript](stronger.txt). Multiplicities in these loops count tests, not inequivalent configurations.

The program [stronger.cpp](stronger.cpp) includes [fibres.cpp](fibres.cpp) and uses its exact 19-set census. Both files are needed. Run in their common directory with a C++20 compiler.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic stronger.cpp -o stronger
./stronger
```

The output labels the representative number, elapsed processor time in seconds, and cumulative number of full peeling tests. For each reached depth the two numbers separated by a colon count visited states and the accepted branches which remove a point of the 18-set. Timings depend on hardware.

## Search invariant

Let $H=\mathbb F_7^2$. Suppose that a reducible set in $H\times\mathbb F_3$ has fibres $A,B,C$ of sizes 18, 19, 19. A permutation of the three labels is affine. In a valid peeling order let $B$ be the first of the two 19-sets to lose a point. A common affine map on $H$ puts $B$ in the list of 89 representatives. The code loops over every $C$ in the census, and every internally free first point $i$ of $B$.

Write $R_x(Y)=2x-Y$ and $G(b,c)=H\setminus((b+c)/2)$. For each initial pair, the program checks $|G(B,C)|\le1$ by table lookup. The table stores for each of the seven rows of $C$ and each 7-bit trace the complement of its set of half-sums with $B$. Intersecting these seven complements gives $G(B,C)$ exactly. Thus at most one point of $A$ was removed before $i$. For any $A$ we have $A\subset U=H\setminus(B\cap C)$ because a common point would complete a vertical triple with all three sites midpoints. Let $V=U\setminus R_i(C)$.

* With $i$ first overall, all 18 points of $A$ must be in $V$.
* With $g$ first overall, $g$ must be the unique gap in $G(B,C)$ and belong to $U$. The remaining 17 points must be in $V\setminus\{g\}$, with at most one endpoint from each pair reflected in $g$.

The search state $(a,b,c,u,n)$ records the points $a$ already peeled from $A$, the residual sets $b,c$ of $B,C$, and a pool $u$ containing the $n$ remaining points of $A$. The program takes all branches of the following three types.

1. To peel $x$ from $b$, it must be internally free in $b$. Remove $R_x(c)$ from the pool and proceed only if at least $n$ sites remain. The same rule with $b,c$ exchanged applies in the other layer.
2. To peel $g$ from the unknown layer, it must belong to $u\cap G(b,c)$. Delete $g$ from $u$. For each earlier $p\in a$ also delete $2p-g$ because $p$ was free when $g$ and all currently remaining points were present. Denote this new pool by $v$. The site $g$ is absent from $v$, so the reflection pairs in $v$ are disjoint and their count is $|v\cap R_g(v)|/2$. Proceed only if $|v|-|v\cap R_g(v)|/2\ge n-1$, then add $g$ to $a$ and decrease $n$ by one.
3. Starting at depth six with at most three spare sites, or at depth eighteen regardless of spare sites, enumerate all $n$-subsets $T$ of $u$ and run an exact simultaneous peel on the original triple $(a\cup T,B,C)$.

Every actual peeling order follows one of these branches. Pool conditions may leave extra candidates, which the final test checks from scratch. Each fixed pair $(B,C)$ and each possible first point of $B$ are included. Each branch shortens the residual problem and the test in step 3 replaces all further branching at its stopping threshold.

## Consequence for the torus

Excluding the profile $(18,19,19)$ excludes every profile of total size at least 56 by heredity and the 19-point single-fibre bound. Thus every translate of $H\times\mathbb F_3$ has at most 55 points of a reducible set. In $(\mathbb Z/21)^2\simeq H\times\mathbb F_3^2$, if all nine fibres have size at most 18 then there are at most 162 points. Otherwise fix a fibre of size 19. The four lines through its label in $\mathbb F_3^2$ partition the other labels into four pairs. Each pair contributes at most $55-19=36$, giving

$$M(21,2)\le19+4\cdot36=163,\qquad v_2\le163/441.$$

The last inference is the random-translate argument of [Elsholtz and Roth, Proposition 7.5(b)](https://arxiv.org/pdf/2611.40206v1#page=26). This is an upper bound and leaves equality open.
