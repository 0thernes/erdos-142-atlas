# What equality at cutoff 19 forces in an aperiodic word

Let $b=(b_n)_{n\in\mathbb Z}$ be a binary word with no triple of ones at any positive step $1,\ldots,19$. Its largest possible limiting density is $\rho=8/27$. On **every sequence of intervals** whose lengths tend to infinity and whose occupied fractions tend to $\rho$, almost every fixed-length window agrees with a maximizing periodic word. On the same intervals, the fraction of sites ending an all-one progression of step 27 tends to **exactly $8/27$**. The periodic word matching a window may change. An explicit maximizing word below has limiting disagreement at least $7/27$ with every single periodic maximizer.

The graph and its 81 periodic maximizers are computer-assisted inputs from Neon and the subsequent equality-graph replay. A separate certificate controls the number of directed changes at lag 27. The finite inequalities, classification of invariant measures, and aperiodic construction below are deductions from these inputs. The maximizing density and all conclusions about maximizing words also hold at cutoffs 20 through 26, since those words obey the cutoff-19 constraints and all 81 maximizing cycles survive. [Neon's bound and independent replay](../lab/neon_plateau_replay/README.md) · [Equality graph and proofs](../lab/astra_step27/README.md) · [Machine-readable orbit list and counts](../lab/astra_step27/result.json)

## A finite inequality for changes of phase

Use the graph of admissible 38-bit histories. The edge at time $n$ appends $b_n$. For an interval $I=[a,a+L-1]$ of appended sites, put $A=\sum_{n\in I}b_n$. Let $q$ count edges of strictly positive integer slack

$$s(u,v)=h(u)-h(v)-(27b_n-8).$$

The verified potential takes values between 0 and 104. Telescoping and $s\le112$ give

$$q\ \le\ \sum_I s=8L-27A+h(u_{\rm first})-h(u_{\rm last})\ \le\ 112q.$$

Here $u_{\rm first}$ is the vertex just before the first appended bit and $u_{\rm last}$ is the vertex just after the last. In particular $q\le8L-27A+104$. On intervals of growing length, $A/L\to\rho$ if and only if $q/L\to0$. [Integer potential verification](../lab/neon_plateau_replay/audit.cpp)

Call an edge *critical* if it lies on one of the maximizing cycles. Let $E$ count all other edges of the interval, including tight edges outside those cycles. Deleting the $q$ positive-slack edges leaves at most $q+1$ tight runs. In each run at most 126 edges can start outside the surviving incoming core, by the recorded peeling depth. A tight edge from the core stays in the core. Its 3,496 vertices form 81 simple cyclic strongly connected components of 27 vertices each and $3496-81\cdot27=1309$ singleton acyclic components. Contracting components leaves an acyclic graph with $1390$ vertices. A path can cross components at most $1389$ times. Every internal edge of a cyclic component is critical. Consequently

$$q\ \le E\ \le q+(126+1389)(q+1)=1516q+1515.$$

This numerical constant uses a count of components and makes no optimality assertion. The proof also shows that removing the $E$ edges partitions the others into runs, each following a **single** critical cycle. For a fixed window of $m$ consecutive edges, at most $mE$ windows wholly inside $I$ can meet a noncritical edge. Endpoint conventions change at most $2m$ additional windows. Thus density maximization is equivalent to spending a $1-o(1)$ fraction of edges inside critical cycles. [Graph construction and component checks](../lab/astra_step27/replay.py) · [Core counts](../lab/astra_step27/result.json)

## How many step-27 progressions survive?

Let $B(I)$ count directed changes $b_n=1,\ b_{n-27}=0$ with $n\in I$. On a critical edge, its 38-bit starting history and the appended bit come from one period-27 sequence. Therefore $b_n=b_{n-27}$ on that edge, even if the path has only just entered the cycle. Both directions of change are confined to the $E$ exceptional edges, and in particular $B(I)\le E$. Counting just the directed changes suffices for triples.

Write $T(I)=\sum_{n\in I}b_nb_{n-27}b_{n-54}$. If $b_n=1$ fails to end such a triple, there is a directed change at $n$ or $n-27$. Shifting the interval by 27 introduces at most 27 indices. Hence

$$0\le A-T(I)\le B(I)+B(I-27)\le2B(I)+27.$$

It follows that $T(I)/L\to8/27$ on every optimizing sequence of intervals. Counting only triples contained entirely in $I$ changes the answer by at most 54 endpoints. The condition $B(I)=o(L)$ alone is insufficient for maximization, as the all-zero word shows.

**A sharper finite estimate.** Restrict to $I$ and replace all exterior bits by zeros. The resulting finite word remains admissible. Let $m$ count the starts of its runs of ones along the 27 individual residue classes modulo 27. The separate marker certificate gives a nonnegative potential bounded by $H=112$ whose drop on an edge appending $b_n$ is at least $27b_n-8+\mathbf1_{\{b_n=1,\ b_{n-27}=0\}}$. Summation gives $m\le8L-27A+112$. A run of length $\ell$ contributes $\max(0,\ell-2)$ fully contained step-27 triples. If $s$ counts singleton runs, the exact count is $T_{\rm in}(I)=A-2m+s$. Therefore every admissible interval satisfies

$$T_{\rm in}(I)\ \ge\ 55A-16L-224+s.$$

This gives the optimizing triple limit directly since $55(8/27)-16=8/27$. More generally the limiting lower triple frequency at any occupied density $\alpha$ is at least $\max(0,55\alpha-16)$. If step 27 is forbidden as well, then $T_{\rm in}(I)=0$ and $\beta_3([19]\cup\{27\})\le16/55$, which also bounds $\beta_3([27])$. These are unrestricted upper bounds. [Marker potential and replay](../lab/astra_phase_breaks/README.md) · [All-edge verification code](../lab/astra_phase_breaks/phase.cpp)

A fresh local compilation of the marker verifier with argument `1/1` returned `certificate 1/1 211 19925242 0 112`. It checked all 19,925,242 edges, with minimum residual zero and maximum potential 112.

## Triple counts at every step, including growing ranges

For this paragraph write $S=\{n\in I:b_n=1\}$, zero-extended outside $I$, and $A=|S|$. Its number of directed phase changes is $m=|S\setminus(S+27)|$. Center the triples and count only those fully contained in $I$ by putting $C_d=|S\cap(S+d)\cap(S-d)|$. In particular $C_0=A$, and $C_r=0$ for $1\le |r|\le19$. Write $d=27q+r$ with $|r|\le13$.

Because $S$ is finite, $|(S+27)\setminus S|=|S\setminus(S+27)|=m$. Telescoping through $|q|$ shifts by $27$ shows that the one-sided set difference between a translate of $S$ and its translate by $27q$ has size at most $|q|m$ in either direction. A center counted by $C_d$ but not by $C_r$ must lie in $(S+d)\setminus(S+r)$ or $(S-d)\setminus(S-r)$. Each difference has size at most $|q|m$. The same argument with $d$ and $r$ reversed bounds the opposite discrepancy. Thus, for **every** integer $d$ on every finite admissible interval,

$$
\left|C_d-\mathbf1_{\{27\mid d\}}A\right|
\ \le\ 2|q|m
\ \le\ 2|q|\,(8L-27A+112).
$$

Any alternative representative with $|r|\le19$ also works and can sometimes reduce $|q|$. On optimizing intervals this estimate gives limiting triple frequency $8/27$ when $27\mid d$ and zero otherwise for each fixed $d$. The conclusion holds **uniformly** for $1\le d\le D_L$ whenever $D_L(8L-27A+112)=o(L)$, even if $D_L$ grows. Counting triples in the original infinite word with only their centers required to belong to $I$ changes at most $2|d|$ centers. In the stated growing range this boundary error is uniform and negligible, since the baseline bound $27A\le8L+104$ gives $8L-27A+112\ge8$. For fixed steps, an independent derivation is to inspect the critical cycles, each of which avoids every nonzero step modulo 27. [Ternary classification and cyclic checks](../lab/astra_step27/README.md) · [Marker potential](../lab/astra_phase_breaks/phase.cpp)

Pairs at steps 9 and 18 also have a universal limiting frequency, **$4/27$**, on every optimizing interval sequence. On each critical orbit, four occupied residue classes modulo 9 each retain two of their three lifts modulo 27. Translation by 9 or 18 sends either such two-element subset to a different one, leaving exactly one common point in each class. The remaining $o(L)$ exceptional windows do not affect the limit. At a fixed step with $v$ factors of 3, $0\le v<3$, the pair count per maximizing period lies between $2^v$ and 4. For the lower bound, translation fixes each of the $2^v$ retained prefixes modulo $3^v$. From any common prefix two retained children out of three in each tree have a common child, continuing to depth three. For the upper bound, the cyclic runs along a nonzero step have length at most two, so every occupied pair consumes two of the eight points. Direct enumeration of all 81 saved words at each of the 26 nonzero residue steps gives exactly the integer ranges $1,2,3,4$ for $v=0$, $2,3,4$ for $v=1$, and $4$ for $v=2$. [Periodic words](../lab/astra_step27/result.json)

## Which infinite words and invariant measures attain equality?

Let $X$ be the space of these admissible two-sided words and $\sigma$ the shift. The empirical measure on $I$ is $\mu_I=L^{-1}\sum_{n\in I}\delta_{\sigma^n b}$. Every weak limit along growing intervals is shift invariant. Applying $\sigma$ changes the average of any bounded test function by at most $2\lVert f\rVert_\infty/L$. The occupation integral of $\mu_I$ is exactly $A/L$.

For a shift-invariant probability measure $\mu$ on $X$, the integral of the slack is $8-27\int b_0\,d\mu$. A maximizing measure gives zero probability to positive-slack edges. By shift invariance, almost every path has only tight edges at every integer time. On any such path the preceding bound with $q=0$ gives $E\le1515$ on every finite interval. Taking expectations on length $L$ gives $L\mu(\text{edge is noncritical})\le1515$. Letting $L$ grow shows that almost surely **every** edge is critical. The path then stays on a single one of the 81 disjoint cycles. An invariant law on one finite cycle assigns equal mass to its 27 translates. Conversely every mixture of these uniform laws has mean $\rho$.

The maximizing invariant measures are therefore exactly the simplex with these 81 orbit measures as vertices. Its ergodic members are exactly the 81 individual orbit measures. A word with ordinary prefix density $\rho$ has every prefix empirical limit in this simplex, and the converse follows by compactness of probability measures on $X$. If only the **upper prefix density** equals $\rho$, there is at least one such maximizing subsequential limit. An analogous statement for upper Banach density permits the long intervals to move. The conclusions about phase changes and triple density apply along the optimizing subsequences. For example, alternate blocks of an optimal period and of zeros, choosing block $j$ longer than $j$ times the total previous length and at least 54. The ending densities tend to $\rho$ and zero along the two respective subsequences. For one-sided words the same conclusions at growing positive times follow by extending with zeros to the left.

Every choice of mixture weights $w_1,\ldots,w_{81}$ can actually occur as the full prefix empirical limit of a single admissible word. At stage $j$, take $\lfloor jw_i\rfloor$ complete periods from orbit $i$, in order, with a 54-zero guard between pieces and between stages. The rounding and guard overhead is bounded per stage. The total length through stage $J$ grows quadratically in $J$, and omitting the last incomplete stage changes only $O(J)$ sites. For any fixed window size the frequency of windows meeting a guard tends to zero. The other windows have the orbit frequencies with weights tending to $w_i$.

## Equality can stay far from every fixed periodic maximizer

Fix the absolute residues throughout the construction and take the following two patterns modulo 27.

$$P=\{0,1,3,4,9,10,12,13\},\qquad Q=\{5,7,8,10,14,19,25,26\}.$$

The first is the ordinary ternary digit construction. The second is Neon's explicit witness. They belong to distinct rotation classes in the saved list. Their lexicographically least rotations are respectively `000000000000011011000011011` and `000001011010001000010000011`. They intersect only at residue 10, so $|P\mathbin{\triangle}Q|=14$. [Orbit list](../lab/astra_step27/result.json) · [Neon's witness](../lab/neon_plateau_replay/README.md)

For each stage $j=1,2,\ldots$, concatenate $27j$ sites of $P$, 54 zeros, $27j$ sites of $Q$, and 54 zeros. The gaps prevent triples crossing between pieces, since a forbidden triple spans at most 38 sites. The construction has ordinary density $8/27$. After $J$ stages the nonzero-pattern blocks have total length $27J(J+1)$ and the zero gaps have total length $108J$. An incomplete stage costs only $O(J)$ sites. The two sorts of occupied-pattern blocks each account for half of all sites in the limit.

For **any** 27-periodic comparison word with occupied residue set $R$, the ordinary density of the disagreement set exists and equals

$$\frac{|P\mathbin{\triangle}R|+|Q\mathbin{\triangle}R|}{54}
\ \ge\ \frac{|P\mathbin{\triangle}Q|}{54}=\frac7{27}.$$

Equality is attained by $R=P$ and by $R=Q$. The estimate includes all translates of every optimal orbit. Edits on a set of density zero therefore cannot turn this word into any periodic optimizer. Yet every change $b_n\ne b_{n-27}$ lies within 27 sites of a block boundary. The neighborhoods of the boundaries have zero upper Banach density. There are four boundaries per stage, and after discarding finitely many early stages, each pair of gap boundaries is separated from the next pair by an arbitrarily long patterned block. Extension by zeros to negative coordinates preserves the assertion about the breaks. The prefix empirical measures converge to the half-and-half mixture of the two orbit measures since any fixed window crosses a boundary with frequency tending to zero. Thus the frequency of local phase changes can vanish even when two distinct optimal patterns each account for half of the infinite word.
