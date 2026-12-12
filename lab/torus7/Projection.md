# A ten-step obstruction on the two larger fibres

This computer-assisted check independently reconstructs the 19-point family and tests the profile $(18,19,19)$ using only the deletion order in the two larger fibres. The sources are [Projection.cpp](Projection.cpp) and its [run transcript](Projection.txt). No masks, solver or other source files are needed.

```sh
g++ -O3 -std=c++20 -Wall -Wextra -Werror -pedantic Projection.cpp -o projection
./projection
```

For the recorded run on Windows with MinGW, the extra flags were `-static -march=native`. The first avoids reliance on a runtime DLL from a different compiler, the second enables hardware-dependent optimizations such as population counts.

## Projection lemma

Write $H=\mathbb F_7^2$, and suppose $A,B,C$ are fibres of a reducible subset of $H\times\mathbb F_3$ of respective sizes $18,19,19$. Fix a valid order. Project it to the subsequence of the 38 deletions in $B$ and $C$, interchanging their names if necessary to put a $B$ deletion first. Such an interchange is affine in $\mathbb F_3$.

For residual sets $b\subseteq B,c\subseteq C$, put

$$
G(b,c)=H\setminus\{(y+z)/2:y\in b,\ z\in c\},\qquad R_x(c)=\{2x-z:z\in c\}.
$$

Maintain a pool $U$ containing the **entire initial** $A$. Start with $H\setminus(B\cap C)$, since three vertically aligned sites would form a subset with no free point. For a projected deletion $x$ from $b$, require that $x$ be free inside $b$ and replace

$$
U\longleftarrow U\cap\bigl(G(b,c)\cup(H\setminus R_x(c))\bigr)
$$

before removing $x$ from $b$. For a deletion from $c$ exchange the two roles.

**Proof of the invariant.** Fix $a\in A$. If already deleted, the opposite fibres at its deletion contained $b,c$. Its freedom then forces $a\in G(b,c)$. If still present, it cannot belong to $R_x(c)$ because the corresponding member of $c$ and $a$ would block $x$. In both cases $a$ remains in the pool. This argument does not require a bound on the size of a gap and does not impose any internal constraints on the order in $A$. Discarding a pool with fewer than 18 sites is therefore sound. A genuine order must have a surviving path of length 38. It suffices to show there is no surviving path of length ten.

The [Lean proof](Projection.lean) checks this invariant using only the standard library. Give each point its deletion index. The predicate `Valid` expresses freedom at that index using the two coordinate equations. Theorems `initial_preserves`, `internally_free`, `update_preserves` and `pool_preserves` verify the starting exclusion, the within-layer test, one update and preservation for every sequence of such updates. The proof allows either order of the two larger labels. The bridge from the C++ masks to the mathematical sets and the enumeration itself still require review. The [dependency reports](checks.txt) come from the command below.

```sh
lean +leanprover/lean4:v4.35.0 -j1 -DwarningAsError=true Projection.lean
```

## Implementation and coverage

1. The 7-grid search normalizes the first two free sites to $(0,0),(1,0)$ using an affine change of coordinates. Each line of a reducible set has at most four members, by reflecting the other six sites in a free member of its trace. The program pairs opposite rows and checks their anchor obstructions directly. It enumerates all row masks of size at most four, verifies that each legal row pair has total size at most six, and tests the 56 lines using vertical lines and $y=mx+c$. It checks reducibility by deleting one free point at a time. For 20 sites the 6,473,439 candidates give 476 line survivors and no reducible sets. For 19 sites the 36,640,632 candidates give 148,960 line survivors and 5,460 normalized sets.
2. For each least remaining normalized mask, apply all nonsingular two-by-two matrices and all translations. Each such orbit removes its normalized members. The program checks disjointness after expansion. This gives 89 representatives and 8,742,384 distinct sets. Normalize $B$ by an affine map applied to all three layers. Every $C$ remains possible, and the first projected deletion can be any internally free site of $B$.
3. Midpoints use coordinate addition modulo seven followed by addition of seven for an odd result and ordinary integer halving. Reflection is recovered by solving the midpoint equation over all endpoint pairs. The program checks uniqueness of its mate. Five ten-bit lookup blocks combine these computations, with unused bits zero in the final block. The gap at the root and after the first deletion is computed as a complement of a union. Later only pool sites need be tested for membership of the gap.
4. The program tries every internally free next point of each residual fibre. In the first step it uses only $B$, by the relabeling above. The initial gap and the gap after that special step use lookup tables. Thereafter each site in the pool is checked by reflection. The program fails if any surviving path reaches depth twelve. The enumeration actually exhausts all paths at depth ten, before that safety check can affect the result. There is no terminal test on possible choices of $A$.

## Counts and implication

The 89 representatives have 109 choices of internally free first site in total, giving $109\cdot 8{,}742{,}384=952{,}919{,}856$ initial triples of representative, first site and opposite fibre. The counts below include multiplicity. The initial gap is nonempty for 2,450 pairs of representative and opposite fibre and has size one in each such case. These gap counts are diagnostics only.

| Projected deletions | Surviving paths |
|---:|---:|
| 1 | 952,852,480 |
| 2 | 561,378,987 |
| 3 | 6,003,312 |
| 4 | 94,222 |
| 5 | 4,979 |
| 6 | 885 |
| 7 | 222 |
| 8 | 78 |
| 9 | 37 |
| 10 | 0 |

The empty tenth level excludes the profile $(18,19,19)$. A reducible subset of $H\times\mathbb F_3$ has size at most 55, since all its fibres have size at most 19 and a larger total would contain this profile by heredity.

In $H\times\mathbb F_3^2$ all nine fibres of size at most 18 give at most 162 sites. Otherwise, at a 19-point fibre the four quotient lines through its label partition the other labels into pairs, each contributing at most $55-19=36$. Consequently $M(21,2)\le19+4\cdot36=163$. This check is a finite C++ computation and carries no claim of Lean verification or of equality at 163.
