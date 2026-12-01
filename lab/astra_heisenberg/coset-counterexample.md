# Coset cardinality misses four- and five-term progressions in the 64-point Heisenberg group

**Proof-checked correction to MC29 and MCB17.** Write $c_k(m)$ for the maximum size of a subset of the cyclic group of order $m$ avoiding $k$ distinct terms in arithmetic progression. If a set $A$ in a finite group avoids all such right progressions, then $|A\cap a\langle g\rangle|\le c_k(\operatorname{ord}g)$ for every $a,g$. Indeed, the identification $j\mapsto ag^j$ sends a cyclic progression with difference $s$ to a right progression with increment $g^s$. The converse fails on one of the groups used in COMB-044. [Original register entry](../../FINDINGS.tsv) · [Kernel-checked counterexamples](CosetCounterexample.lean)

Take $g=(1,1,0)$ in $H_4$ under the group law $(x,y,z)(u,v,w)=(x+u,y+v,z+w+xv)$ modulo four. For $A$ take the first five powers of $g$, starting at the identity. In order they are

$$
(0,0,0),\quad(1,1,0),\quad(2,2,1),\quad(3,3,3),\quad(0,0,2).
$$

These are five distinct terms of a forbidden progression. Nevertheless $A$ passes **every** coset-cardinality inequality. Every increment has order 1, 2, 4 or 8. For the first three orders all points of the cyclic group are allowed, so any intersection automatically meets the bound. At order eight the cyclic capacity is six. Every intersection with $A$ has size at most five. For a direct check of six, omitting residues 0 and 4 leaves six points and meets every five-term progression with distinct terms: each such increment is odd and the two omitted sites are opposite on its cycle. Any seven occupied sites on the step-one cycle contain five consecutive occupied sites. The Lean checker independently exhausts all 256 cyclic masks. [Original group law and progression predicate](FiveTerm.lean) · [Capacity and every-coset theorem](CosetCounterexample.lean)

The same error is visible in $\mathbb Z/7$ at $k=3$. The sets $\{0,1,2\}$ and $\{0,1,3\}$ both have the maximum allowed cyclic cardinality, three. The first contains a step-one triple. The second is triple-free. For a nonzero step the sole coset is the full seven-point group, and the zero step gives singletons. Lean checks both sets against all 49 basepoint and increment pairs.

At $k=4$ take only the **first four** displayed powers in $H_4$. The cyclic capacities for orders 1, 2, 4 and 8 are now 1, 2, 3 and 5. The order-four case needs a separate argument. If an order-four coset contained all four powers, it would contain both the identity and $g$. A coset containing the identity is a subgroup, and a subgroup of order four cannot contain this element of order eight. The other capacities follow immediately from the sizes. Lean checks the bound over every order-four coset and proves that the selected set is a forbidden four-term progression.

Thus the coset inequalities alone give a relaxation. They can supply an upper bound when maximized, and equality of two reported objective values can coexist with different feasible sets. A construction produced by this relaxation needs a progression check before its cardinality can serve as a lower bound. The separate exact upper proof and explicit 48-point witness for $H_4$ continue to establish that optimum. [Group optimum proof](FiveTerm.lean)

**Derived scope at modulus five.** In $H_5$ every nonidentity increment has order five. Indeed the fifth power has coordinates $(5u,5v,5w+10uv)$, all zero modulo five. Any four sites of a five-cycle are consecutive starting just after the missing site, and five selected sites fill the cycle. Thus the bounds of three for $k=4$ and four for $k=5$ do characterize feasibility on each such line. This argument says nothing about whether a particular optimizer run completed its search. [Odd-modulus progression model](OddCoordinates.lean)

## Replay

With Lean 4.35.0, compile `FiveTerm.lean` to a fresh module directory and set `LEAN_PATH` to that directory. From `lab/astra_heisenberg` the commands are

```sh
out=$(mktemp -d)
lean +leanprover/lean4:v4.35.0 -DwarningAsError=true -o "$out/FiveTerm.olean" FiveTerm.lean
LEAN_PATH="$out" lean +leanprover/lean4:v4.35.0 -DwarningAsError=true CosetCounterexample.lean
```

At replay, `cyclic_capacities`, `four_capacities`, `all_seven_cosets`, `seven_bad_and_good` and `exact_order` reported only `propext`. The theorems `heisenberg_counterexample`, `order_four_cosets` and `heisenberg_four_counterexample` reported `propext`, `Classical.choice` and `Quot.sound`.
