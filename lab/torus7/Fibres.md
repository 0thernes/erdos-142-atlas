# A three-fibre obstruction for reducible sets

**Computer-assisted.** The deterministic [C++20 verifier](fibres.cpp) establishes

$$M(7,2)=19,\qquad M(21,2)\le166,\qquad v_2\le166/441.$$

Here $M(m,2)$ is the maximum cardinality of a reducible subset of $(\mathbb Z/m)^2$, and $v_2$ is the supremum of the normalized area of measurable reducible sets in the two-dimensional torus. The definitions and the grid comparison are in [Elsholtz and Roth, Section 7, Proposition 7.5(b)](https://arxiv.org/pdf/2611.40206v1#page=26). They ask for the optimal area and give the ceiling $2/5$. This argument decreases that ceiling by $52/2205$, without changing an integer lower bound or the exponent in Erdős #142. The exact value of $v_2$ remains open.

## Reproduction

Run from this directory with a C++20 compiler. The program takes no external data, uses unsigned 64-bit integer masks and checks every reported count even when compiled with assertions disabled.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic fibres.cpp -o fibres
./fibres
```

The optional compiler flag `-march=native` accelerates bit counting on supported machines. Peak memory is dominated by two collections of 49-bit masks for the extremizers and their incidences. The text transcript is in [fibres.txt](fibres.txt). The three-fibre search is a separate computer-assisted argument. The Lean proof of the 7-grid result alone does not certify this search.

## Why the search is exhaustive

Write $H=\mathbb F_7^2$. A point $p$ is free in $S$ when no distinct $x,y\in S$ satisfy $x+y=2p$. Reducibility requires every nonempty subset to have a free point. A finite set is reducible exactly when repeatedly deleting free points empties it. Indeed, a nonempty terminal remainder violates the definition. Conversely the earliest deleted point in any nonempty subset is free there. The same reasoning allows deletion of the whole current batch of free points at once.

**Single fibres.** Number $(x,y)$ by $x+7y$. An affine bijection can take the first two points of a peeling order to $(0,0),(1,0)$. Every line has at most four members because reflecting about a free point of the trace partitions the other six sites into three forbidden pairs. The row $y=0$ must contain both anchors. Check that the first is free and then that the second is free *after deleting the first*. Pair rows $y$ and $-y$ for $y=1,2,3$. For each pair, enumerate both 7-bit rows of size at most four, rejecting pairs containing endpoints reflected in either anchor. Direct enumeration verifies the total size of each row pair is at most six. Combining the surviving choices subject to the target cardinality covers every normalized candidate. The other 49 lines have equations $x+ky=c$. After testing their caps, peel the remainder without the first two points.

For size 20 there are 6,473,439 candidates before these 49 line tests and none survives peeling. Any larger reducible set would contain a reducible 20-set. For size 19 there are 36,640,632 candidates, 148,960 pass the lines, and 5,460 pass peeling. Expand each new orbit representative under all $49\cdot48\cdot42=98,784$ affine bijections and erase its normalized images from the remaining list. This produces 89 orbits, 88 of size 98,784 and one of size 49,392. Of the 89 representatives, 69 have one free point initially and 20 have two. The 8,742,384 distinct images are exactly the family $\mathcal F$ of reducible 19-sets in $H$.

**Three fibres.** Suppose a reducible set in $H\times\mathbb F_3$ has three fibres $A,B,C\in\mathcal F$. Name them in order of first deletion. Any permutation of the three labels is affine. Apply a common affine change in $H$ so that $B$ is an orbit representative. For each of the $89\cdot8,742,384$ choices of $B,C$ compute

$$G=H\setminus\{(b+c)/2:b\in B,\ c\in C\}.$$

The test for $p\in G$ is $(2p-B)\cap C=\varnothing$. There are 778,069,726 pairs with no gap, 2,450 with a single gap, and none with more. Every point removed from $A$ before the first removal from $B$ lies in $G$, because the other two fibres are still intact. Thus $G=\{g\}$ and exactly $g$ has been removed from $A$ when the first $b\in B$ is removed. In particular $g$ is free in $A$ and $b$ is free in $B$.

The conditions

$$A\cap B\cap C=\varnothing,\qquad (A\setminus\{g\})\cap(2b-C)=\varnothing$$

are necessary. A common point would give a vertical triple in $H\times\mathbb F_3$ with every member a midpoint, and the second condition holds by freedom of $b$ after deleting $g$. For each free $b$, reject $g\in B\cap C$ and test each $A$ with free $g$ against both restrictions. Each site is free in exactly 217,728 members of $\mathcal F$. There are 682,795,008 loop visits, counting multiplicities, and 227 require a full simultaneous peeling test. None empties. In the latter test the midpoints in a fibre are precisely its internal midpoints together with the half-sums of the other two fibres. This excludes three full fibres.

**Torus consequence.** Identify $(\mathbb Z/21)^2$ with $H\times\mathbb F_3^2$ by the Chinese remainder theorem. Among the nine $H$-fibres of a reducible set, the 19-point fibres form a cap in $\mathbb F_3^2$ by restricting to any affine line of the quotient. A cap there has at most four points. Indeed five points would determine ten pairs, but in each of the four directions at most two disjoint pairs are possible. All other fibres have size at most 18. Hence the total is at most $9\cdot18+4=166$. Intersect any measurable reducible subset of the torus with a uniform translate of its 21-torsion grid. Its expected count is 441 times its area, and its count is always at most 166. This proves the stated area bound.
