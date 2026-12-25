# Arithmetic tensor geometry and labelled digit-carry obstructions

Research verification note. 25 December 2026 UTC. AI-assisted finite mathematical
exploration; not a claim of priority or progress on the asymptotic
Behrend constant itself.

## Source reading

Both papers are OpenAI preprints, attributed to OpenAI in their
individual citation metadata, from pinned openai/math revision
25d68c071b4859f800ddbe07a3d51f37830104d2.

1. [Arithmetic tensor geometry, December 11, 2026, source §§1.1–1.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L125-L278).
   Here a placed tensor has indexed factors at Euclidean locations;
   restrictions are separate linear maps at each location; multiple
   legs at one location can be acted on jointly. For a shared index
   diagonal on I of size d, the geometric value is half the perimeter
   of conv(I) times binary log d. Theorem "Planar spectral functionals
   and the two-error bound" controls approximation of a product of
   shared indices by dyadic arrays under simultaneous norm and
   divisible errors. Its corollary is an asymptotic lower bound on
   wire length for such approximations. This theorem does not
   apply automatically to arbitrary 3AP-free supports.
   The paper's [rank bound under two errors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L477)
   explicitly treats a target product of shared indices, whose
   flattening is an all-ones block matrix tensored with an identity.
   This structural hypothesis matters.

2. [Simultaneous adelic comparison and arithmetic tensor geometry, December 14, 2026, definitions and theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L121-L278).
   Theorem 1.3 gives a geometric functional H and one local law per
   prime, used simultaneously for every integral nonzero placed tensor
   and every positive lambda. It bounds local values by H and the
   global sum of expected losses by lambda times h_infinity.
   For an integral matrix at two sites one unit apart, rank q and
   nonzero Smith invariant factors d_j give exact
   H=log q and P_{p,lambda}=log Σ_j |d_j|_p^lambda. At fixed scale
   the same realization can be used for two related tensors. The
   paper's [recording definition](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex#L324-L399)
   appends a basis vector indexed by a function of existing assignments;
   record costs are compared by evaluating both tensors at the same
   local realization. Keeping a record can be more informative than
   aggregating it away. This is motivation, not an imported proof of
   a new 4c asymptotic bound.

The OpenAI repository describes its collection as raw research
outputs at different levels of formal verification. The finite
theorems below do not assume either external preprint as an axiom.

## 1. Exact carry tensor and its closed boundary

For base B=10 and digit alphabet D⊆{0,...,9}, define
T_D(x,y,z,c,c')=1 if x,z,y∈D, c,c'∈{-1,0,1}, and
x+z−2y+c=10c'; otherwise 0. Its two-leg aggregate M_D(c,c') sums
the digit indices. All entries are nonnegative integers. For
length n digit words, x+z=2y iff their digit residual admits an
integer carry path from 0 to 0. This equivalence follows by exact
telescoping; the forward direction also follows by choosing the
next carry as the negative of the remaining residual. For base 10,
the bound |delta+c|≤19 implies any next integer carry is in
{-1,0,1}. Therefore the aggregate (M_D^n)_{0,0} counts all ordered
3AP triples (including the |D|^n constant words). This holds for
every n, not just computed examples.

## 2. Exact counterexample to unlabelled two-leg data sufficiency

The two digit alphabets
  D_safe = {0,2,7}, D_bad = {0,2,5}
are each individually 3AP-free. In carry-state order (-1,0,1),

    M_safe = [[0,0,0], [1,3,1], [0,0,2]]
    M_bad  = [[0,2,0], [1,3,1], [0,0,0]].

Both integral matrices have Smith form diag(1,2,0), with explicit
unimodular witnesses:

    Ps=[[0,1,0],[0,0,1],[1,0,0]]
    Qs=[[1,-1,-3],[0,0,1],[0,1,0]]
    Pb=[[0,1,0],[1,0,0],[0,0,1]]
    Qb=[[1,-3,-1],[0,1,0],[0,0,1]].

Ps M_safe Qs = Pb M_bad Qb = diag(1,2,0), det Ps=1,
det Qs=-1, det Pb=-1, det Qb=1. Their Frobenius norms
squared are both 15. Hence the two-leg matrix functional formula
in the Dec14 paper gives identical geometric and every-prime,
every-scale local values: H=log2, P=log(1+|2|_p^lambda),
h_infinity=log sqrt(15) (the log base is immaterial when consistent).
Even the entire such profile for a single unlabelled transition
matrix cannot certify a labelled closed-loop AP property.

Proof of distinction: in M_safe, entering state -1 kills the path
and entering +1 confines it to +1. The only closed 0→0 paths stay
at 0, and each such edge has exactly three constant digit triples.
Thus (M_safe^n)_{0,0}=3^n for ALL n. In M_bad, 0→-1→0 gives two
additional ordered 3AP triples at depth 2: (0,25,50) and its reverse.
The central count b_n satisfies b_{n+2}=3b_{n+1}+2b_n,
b_0=1, b_1=3. Independent exact word enumeration agrees with both
transfer recurrences through n=6.

This is NOT a counterexample to OpenAI's adelic theorem. That
theorem never asserts its scalar functionals classify tensors or
remember boundary vectors. Indeed our matrices are unimodularly
equivalent precisely because their 0 carry vectors can be moved.

## 3. Constructive repair: retain full state/record labels

Rather than compress T_D to M_D, retain the full five legs
(x,y,z,c,c'). For the cut (x,c')|(y,z,c), every matrix column has
at most one nonzero row: x is uniquely determined by the residual
modulo 10, and c' is then determined. Thus nonempty rows have
disjoint support, giving rank equal to the number of nonempty rows
over ANY field, not just sampled primes.

Both full tensors have seven nonzero entries, but their ranks on
this labelled cut are **6 vs 5**:
  safe rows: (0,0),(2,-1),(2,0),(2,1),(7,0),(7,1)
  bad rows: (0,-1),(0,0),(2,0),(5,0),(5,1).

A placed arrangement with x and c' at site A and y,z,c at site B
separates these lifted matrices by the Dec14 rank formula. More
geometrically, keep x,y,z at three distinct terminal sites and
carry-in/out at separate boundary sites. A directional Gaussian
cut can split exactly (x,c') from (y,z,c) with positive measure
if their placements are separated. The observed cut rank is a
concrete additional geometric diagnostic. It is not the entire H
functional of a general five-leg tensor, which is not evaluated
here. The Dec11 two-error result would bound approximation of a
shared-index target only once its exact hypotheses were verified.

For AP exclusion retain a nontriviality flag on paths. Let
M_0=|D| e_0 e_0^T, M_1=M_D−M_0; M_0 counts exactly the constant
digit choices and M_1 all others. The six-state transfer matrix
has block form [[M_0,M_1],[0,M_D]] in (flag,carry) order. Project
from (0,0) to (1,0) after powering: this exact nonnegative scalar
is the number of nonconstant ordered APs. All n are safe when that
flagged terminal is unreachable at every depth. The exact Python
replay verifies all counts for n=1..6 and Lean proves the
all-depth safe case directly from the carry path and digit residual.

For nonseparable 4c state geometry extend the state to
(c,s_x,s_y,s_z,flag) for the three word-specific geometry states.
Each local transition is a relation tensor with digit and state
legs, not an independently optimized scalar value. Compose by
contracting contiguous copies of a state index at the SAME placed
point; if physically separated, account for wires or explicit
maps rather than silently contracting at distant points. Project
to identical prescribed initial/final carry states and reject
flag=1 reachability. This is an exact finite-automaton AP exclusion
certificate and a practical way to validate a discretized 4c lift.
A finite grid state cap alone does not prove soundness of a
continuous recursive tower or its limiting volume. Before any
4c claim, one needs a sound finite-state abstraction with overlap,
boundary and transfer lemmas, then a lower growth/volume estimate
and the mathematical transfer to the integer r_3(N) construction.

## 4. Simultaneous local syndrome and computation analogy

For all 9,000 assignments of decimal digits x,y,z and carries
c,c' in {-1,0,1}, signed syndrome r=x+z−2y+c−10c' satisfies
|r|≤29. A single mod5 or mod7 test allows false positives.
Simultaneous r=0 mod5 and mod7 implies r=0 as lcm=35>29.
This is a finite exact product-formula/CRT obstruction for the
SAME labelled state transition, not unrelated local witnesses.

Replay: 300 exact zero transitions; mod5 alone accepts 1,800,
mod7 alone 1,284, both exactly 300. In particular a one-unit
carry-index corruption changes the residual by 10, invisible
mod5 but visible mod7. It is an error-detection syndrome test,
not a proved error-correcting code (no distance, decoding radius,
channel model, or rate theorem supplied). The analogy to
catalytic/reversible computation is a bounded carry-state
transducer with an explicit state label and flag. One must preserve
or restore borrowed memory to claim catalytic space improvement;
this note provides no such reversible protocol, speedup,
compression ratio or computing performance claim.

## Reproduction and status

CarryATG.lean contains exact transfer, Smith-witness, height,
labelled row and carry path proofs. lean +leanprover/lean4:v4.36.0
CarryATG.lean; carry_atg_replay.py uses only Python standard library
with exact arithmetic; labelled_cut_profiles.py compares all
five-leg cuts over Q and F2,3,5,7. The all-field labelled-cut rank
claim uses unique columns and disjoint row supports, not a
finite-prime extrapolation.

The two OpenAI source files are retained privately for precise
reading. The published-source links above are pinned. No code was published by this researcher during verification; this is an
independent finite theorem and a constructive research direction.
Neither the exact 4c Behrend constant nor Erdős #142 is solved.


## 5. General invariant certificate for nonseparable state systems

CarryInvariant.lean proves four axiom-free generic results on arbitrary
state types and arbitrary edge relations. Invariant_reachable proves
that a local closure condition P(s) and E(s,t) imply P(t) transports
along every finite path. Invariant_blocks_all_lengths excludes a
terminal outside P at every length. FlagEdge augments any Boolean-
labelled relation with the nontrivial flag; flag_never_clears and
flagged_terminal_certificate provide the exact all-length proof
interface. This turns the research direction into a reusable
mathematical statement: construct a source-aligned closed invariant
for the nonseparable 4c state/carry geometry, prove closure for all
individually admissible transitions, and exclude all bad terminal
states. There is no assumption of finiteness in the Lean theorems.
The finite digit example is an implemented witness of this approach;
continuous geometric and growth-rate hypotheses still need proof.

## Exact primary-source fingerprints

Fetched 25 December 2026 UTC from the pinned openai/math commit
25d68c071b4859f800ddbe07a3d51f37830104d2. Recomputed Git blob hashes
match the GitHub tree. The full third-party source downloads are only
private reading copies and are excluded from the own-work manifest.

- Dec11 build/main.tex: Git blob 0a77d073455e0aad605714aed0fc009598b633a6;
  SHA256 e2535996d9b9d318fd527f56fff8e0480a20027220c37a196bc02f98a44dee23.
- Dec14 build/main.tex: Git blob 440a38e44279db31aef0cc1d03dd94debf1e7a81;
  SHA256 78ff160248ae96732f1a6a4c3867ff9fd77dc1ef1d1c607d367c2d4595332d98.

Previous local campaigns 22_Dec16_Arithmetic_Tensor_Geometry and
23_Dec16_Vandermonde_Cyclotomic_and_ATG_Barriers already contain
related Smith, CRT, slice-rank and spectral-width results, and should
receive credit as context. No exact matching digit pair was found
in a targeted string check of their source/claim files. This does
not establish originality in the mathematical literature. The
present finite example was derived and tested during this pass.

