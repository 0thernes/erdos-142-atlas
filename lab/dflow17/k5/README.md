# Angle 17 • Five-term progressions and a finite period cap

**Computer-assisted.** For $D=25,26$ the largest density among admissible periodic binary words with a period $p\le55$ is exactly $5/9$. Therefore any strict improvement on the W27 lower bound needs a period of at least 56 for either cutoff. The unrestricted bracket remains $[5/9,11/19]$.

## Convention and proof

A period-$p$ support in $\mathbb Z/p\mathbb Z$ is admissible if no five entries $a+jd$ for $0\le j<5$ are all occupied, for every $1\le d\le D$. Test all five entries even when residues coincide. This is precisely the condition for the bi-infinite periodic lift.

The Atlas witness W27 from **AG21F4** attains $5/9$ at both cutoffs. If $p\le D$, difference $p$ forces the empty support. If $p\le2D$ is even, difference $p/2$ forbids occupied antipodal pairs and gives density at most $1/2$. This leaves 13 odd periods from 27 to 51 and period 52 at $D=25$. All these exclusions transfer to $D=26$ by monotonicity, leaving only 53 and 54 for the JavaScript computation through $2D+2$. The separate C++ computation tests 53 through 55 at $D=25$.

For each remaining period through $2D+2$, the permitted differences together with their negatives exhaust the nonzero residues, except possibly the unique involution (when $p=2D+2$). Reversing a progression changes its step to its negative. Multiplication by a unit preserves this family, as does translation.

A support above $5/9$ contains an adjacent pair, since a support disjoint from its translate by 1 has at most half the sites. Its longest run along a unit step has length $r\in\{2,3,4\}$. Apply an affine change of coordinates sending such a run to $0,\ldots,r-1$. Forbid every unit-step run of length $r+1$ and every nonunit-step run of length five. For the upper bound we need only search cardinality $\lfloor5p/9\rfloor+1$. If a larger counterexample existed, one could delete sites outside the normalized run to attain this size. The forbidden configurations remain absent after deletion.

The verifier adds sites in increasing order. Its edge counter tracks the number of missing sites in each forbidden set, after identifying repeated residues. A site is blocked exactly when it is the sole missing site of at least one edge. Each recursive branch either considers every remaining possible next site or certifies that too few unblocked sites remain. No branch reaches the target. The three run lengths are exhaustive, even when a support has multiple normalizations.

For $D=25$ and $p=53,54,55$, the C++ verifier uses translation alone. Choose the longest **ordinary consecutive** run and translate it to $0,\ldots,r-1$. As above, $2\le r\le4$. Forbid runs of length $r+1$ only at step 1, and forbid five-term progressions at every other tested step. This preserves every possible counterexample after the translation. The resulting exclusions transfer to $D=26$ by monotonicity.

## An inequality for arbitrary words

Fix an integer $1\le p\le55$. In any admissible binary window $x$ of length $p+4D$,

$$
\sum_{i=0}^{p-1} x_i
\ \le\ \left\lfloor\frac{5p}{9}\right\rfloor
      + \sum_{a=0}^{4D-1} x_a(1-x_{a+p}).
$$

Indeed, keep a residue if **every** representative in the window is occupied. The retained residues form an admissible periodic support since every five-term progression with start in $[0,p)$ and step at most $D$ fits in the window. Each occupied site in the initial $p$ positions whose residue was discarded has a first later vacancy in its own residue class. Charge the preceding occupied site. These sites are distinct and counted in the second sum.

Averaging over rotations of any admissible periodic word of density $\rho$, with no period cap on that word, gives the same inequality for frequencies. The argument also applies by expectation to stationary random admissible words. For example, $D=25$, $p=52$, and $\rho\ge 5/9$ imply $\Pr(x_0=1,x_{52}=0)\ge 2/225$. Stationarity gives $\Pr(x_0\ne x_{52})\ge 4/225$. This restricts correlations without reducing the upper bound on $\rho$.

## Replay

Run **node period5.mjs** from this directory and compare with **period5-expected.txt**. Each row gives $D$, period, minimum forbidden cardinality, and the three node counts for $r=4,3,2$ respectively. The total is 231,656,734 visits. Counts refer to the JavaScript search with this pruning order. W27 is checked directly over all 702 start-step pairs as a positive control. The first excluded step 27 repeats each occupied residue.

The C++ checker uses bit masks and a different pruning order. Run the following commands on x86-64 with POPCNT support (omit the compiler flag elsewhere). Compare the first two runs together with **period5-cpp.txt** and the last run with **period5-extra.txt**.

    c++ -O3 -std=c++20 -mpopcnt period5.cpp -o period5
    ./period5 52
    ./period5 54 53 26
    ./period5 55 53 25

The prior witness and bracket come from **0thernes Atlas**, finding **AG21F4**, file **lab/higher_lasserre_chain/cutoff_breakthroughs_v021.json**, with the lower witness in **lean/CutoffFrontierV021.lean**. The upper endpoint $11/19$ is quoted from that record. The finite period test is independent of it. Priority beyond the checked corpus is unverified.
