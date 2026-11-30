# The first step after the $8/27$ plateau

Let $\beta_3(S)$ be the limiting maximum occupied fraction of an integer interval when three-term progressions with positive step in $S$ are forbidden. This computer-assisted certificate establishes

$$
\beta_3([27])\le\frac{517}{1746}
=\frac{8}{27}-\frac1{5238}.
$$

Already $\beta_3([19]\cup\{27\})\le1559/5265<8/27$. The certificate also characterizes every maximizing **periodic orbit** throughout cutoffs 19 to 26. There are exactly 81 up to translation, with period 27 and eight occupied residues each. A general infinite sequence with limiting maximum density can include defects of density zero. The classification here concerns the periodic maximizers.

## The equality graph

A state is an admissible binary word of length 38. Append a bit and discard the oldest bit. Appending one is disallowed if the earlier bits at distances $d$ and $2d$ are both occupied for some $1\le d\le19$. Lexicographic enumeration gives 14,273,328 states and 19,925,242 edges. The graph and integer potential are a replay of the earlier D19 construction. [D19 verifier](../neon_plateau_replay/audit.cpp)

For an edge $u\longrightarrow v$ appending $b$, the potential satisfies

$$
h(u)-h(v)-(27b-8)\ge0.
$$

The C++ program reconstructs $h$ from zero by 129 synchronous maximum-weight sweeps, including the final unchanged sweep. It checks the inequality at every edge. The maximum $h$ is 104. A periodic word of density $8/27$ must use only edges with equality, since summing the nonnegative integer slacks around its cycle gives zero.

There are 14,514,241 equality edges. Repeatedly removing all current vertices of incoming degree zero takes 126 nonempty rounds and leaves 3,496 vertices. This removal preserves every directed cycle. The verifier runs two depth-first searches to partition the survivors into strongly connected components. Every component containing a cycle has 27 vertices. Each vertex in it has one internal successor, and following these successors visits the whole component and returns to the start. There are 81 such components. Other equality edges, including edges between components, cannot occur on a maximizing closed walk. The saved output lists the 81 canonical binary words and the verifier tests every cyclic start at each step from 1 through 26. At step 27 any occupied bit repeats at all three positions of a progression in the infinite periodic word.

There is an equivalent description of the entire list. Choose two residue classes modulo three. In each retained class choose two of its three lifts modulo nine. In each of these four classes choose two of its three lifts modulo 27. The $3^{1+2+4}=2187$ choices give distinct eight-point subsets. For any nonzero step modulo 27, its first nonzero ternary digit causes three consecutive progression points to occupy all three children of their common lower-digit prefix. One child was omitted. Hence these sets avoid every such step. Since 8 and 27 are coprime, every set has 27 distinct translations. The resulting 81 words agree exactly, up to rotation, with the ones recovered from the graph.

## A numerical gap

Every path consisting of equality edges visits at most 126 vertices outside the incoming core before entering it, since the removal-round index increases strictly on edges between removed vertices. Every equality edge leaving a surviving vertex ends at another surviving vertex. For each surviving initial vertex, the Python verifier tracks the last 54 bits emitted on a path, with zeros before entry. It keeps the current vertex and history, allows only equality edges, and discards an appended one that completes a prohibited triple. Clearing the history before entry relaxes the constraints.

For additional step 27, the first empty collection of paths is at 69 edges. For additional steps 20 through 27, it is at 68 edges. In the latter case, an all-equality path can therefore emit at most 126 edges through entry and 67 subsequent edges. If it never enters the core its length is smaller. Consequently **every 194 consecutive edges** of a cutoff-27 word incur at least one unit of integer slack. For a word of length $n$ and occupied count $A$, telescope from the all-zero initial history to get

$$
27A-8n\le h(\mathrm{start})-h(\mathrm{end})-\lfloor n/194\rfloor.
$$

Division by $27n$ and passage to the limit proves the bound. With only the extra step 27, use blocks of 195 edges. Neither estimate determines the exact value at cutoff 27.

The later two-gap certificate gives the stronger upper bound $25/86$. The graph calculation above also identifies every maximizing periodic orbit at cutoff 19. [Two-gap certificate and proof](../astra_phase_breaks/README.md)

## Reproduction

Run from the repository root with Python 3 and a C++17-capable g++ on the executable search path.

~~~sh
python -B lab/astra_step27/replay.py --check
~~~

The C++ component uses sorted integer states, compact successors and bounded integer potentials. The Python component uses only its standard library. The command compiles in a temporary directory and compares every field, including the full word list, against the saved output. [Graph construction](tight_core.cpp) · [Orbit and path checks](replay.py) · [Saved results](result.json)
