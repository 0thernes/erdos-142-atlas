# Hybrid interval-residue chunk carry-free classification
25 December 2026 UTC. Private, no public/atlas edits.

B=h q L+r, 0≤r<q, omit additional r digits. Category (a,b) represents
qLa+b+qu, 0≤u<L. Exact carry residual target
L(h c'−A)+(r c'−c−R)/q where A coarse and R residue second differences.
For r=0,L≥3: iff q|(c+R) AND |h c'−A|≤1.
For L≥4 arbitrary remainder: quotient e=(r c'−c−R)/q must be
integer, |e|≤2; iff |D|≤1 OR D=2,e=-2 OR D=-2,e=2,
D=h c'−A. Direct actual fine-digit residual range proves both directions.

For r=0, any full hybrid category language that is carry-free
BEFORE score has density ≤2^(1−n) for odd q and any h; for even q
density ≤((h−1)/h)^(n−1), half bound for h=2, weaker for h≥3.
Fix initial residue and final coarse index, combine symbols
(coarse a_i, next residue b_(i+1)). Odd q: near-half coarse
matching/permutation with next residue shift sign*inv2 mod q;
even h perfect matching, odd h cycles length multiple h,
edge weight 1/2. Endpoints W,W midpoint V, carry sign of coarse
difference. Exact realizability and weighted product cover give
half. Even q: disjoint extreme pairs (h−1,b)↔(0,b+1), middle
singletons; endpoints W,V midpoint W, carry sign coarse difference.
General even-q h≥3 remains open.

## Exact bounded graph enumeration
Unique start, arbitrary accepting subset, homogeneous deterministic
partial graph with ≤2 reachable states. Integer carry graph flags
ANY nonzero carry, terminal carry0. Equivalent to actual carried
AP in full chunks, not overapproximation.
C++ exact-enum.cpp and remainder-h2/h3.cpp source/logs:
h3,q2,r0: 531441 graphs, 484785 reachable, 36447 safe accepting
subsets, 29 canonical SCC matrices, 19 one-state safe alphabets.
h3,q2,r1: same graph/reach counts, 43031 safe F, 29 component forms,
23 one-state safe alphabets.
h2,q2,r1: 6561 graphs, 5265 reachable, 1802 safe F, 11 component
forms, 8 one-state safe alphabets.
Exact SCC diagonal & characteristic evaluation at threshold
prove maximal normalized category growth ≤1/2 in each class.
No general even-q impossibility.

## Other searches EXPLORATORY
Random/annealed larger graphs (130k+ mutations), 300 state-dependent
interval-boundary LP candidates (floating), found no positive gain.
Repeated block SAT h3/q2 length2 size≥10 and h4/q2 length2 size≥17
UNSAT in all 4 safe boundary patterns using solver, not independent
proof replay; h3/q2 length3 target≥28 UNSAT in 3 patterns, last
solver stopped bounded. Incomplete, not theorem evidence. Exploratory
scripts/logs excluded from proof manifest.

## Evidence
AMS paper and clean PDF. Exact Python replay: 4394880 integer
transition controls incl L3 and remainder boundaries; 1890 odd-cover,
1620 even-cover, 2160 actual carried APs. Three exact C++ enum
runs exit0. Lean HybridCarry.lean arithmetic offset gate standard
axioms only; build and fresh checker exit0. No full graph/cover Lean.

No result excludes arbitrary partial chunks, nonuniform widths,
score-aware carry elimination before final score, or unrestricted
4c. No priority claim.
