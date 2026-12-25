# Stateful binary construction and thick carry-free preselection barrier
25 December 2026 UTC. Private research, no public/atlas edits.

## Positive finite-state construction (separate from barrier)
Homogeneous partial deterministic binary DFA, least-significant-first,
unique start 0, ALL states final:
0 --1-→1; 1 --0-→2, --1-→0; 2 --0/1-->0.
Matrix [[0,1,0],[1,0,1],[2,0,0]], characteristic polynomial
X^3-X-2, exact unique positive root λ ∈ (15213/10000,15214/10000)
and λ>sqrt(2). All-state equal-length accepted sets AP-free by
exact reachable triple-state carry product (8 vertices, no
terminal carry0 + unequal endpoints flag). Counts
1,1,2,3,4,7,10,15,24,35,... recurrence A[n]=A[n-2]+2A[n-3],
n≥3, initial 1,1,2. Return-loop code {11,100,101} (LSD order),
primitive matrix gives exponential growth λ, strictly improving
alternating free/fixed bits. Still exponentially sparse, not a
Behrend-rate or global 4c result. Cross-length AP not asserted.

Exact restricted optimum: all deterministic partial binary graphs
with 1,2,3 states, unique start and arbitrary accepting subsets.
Enumerator verify.py exhaustively visits 4,81,4096 graphs; reachable
4,45,1632; safe accepting subsets 3,72,3868 respectively.
Unreachable graph states trimmed; co-reachable SCCs canonicalized
by every permutation, yielding nine matrices. One exact charpoly
X^3-X-2, all other SCCs have certified integer power-row bounds
rho≤15213/10000<λ. Every matrix/power/row sum in verified.json.
No claim of optimality for larger or nondeterministic graphs.

## Thick carry-free preselection obstruction
FULL category interval lift B_i=q_i L_i, L_i≥3, arbitrary accepted
category word set. Every category fibre contains every fine-digit
combination. Exact carry equation for coarse digits a,b,d:
u+w-2v=L_i(q_i c'-(a+d-2b))-c, c,c' in {-1,0,1}.
Fine residual assumes all integers in [-2(L_i-1),2(L_i-1)].
For L_i≥3 transition feasible iff |q_i c'-(a+d-2b)|≤1,
independent of entering c. L_i=2 requires exact interval check
(e.g. c=-1, coarse discrepancy +1 infeasible).
Fix top category. For each lower coordinate, pair near-half
categories; even q partitions into opposite pairs; odd q cycle
edges {a,a+(q-1)/2 mod q} with weights 1/2. Each vertex receives
weight 1, total weight q/2. Any two distinct accepted category
words in same product pair, top equal, yield actual integer AP
with nonzero carry: endpoint categories W,W, midpoint V,
choose exit carry sign(W_i-V_i), terminal carry0, independently
realize each fine-digit transition. Proper because nonzero carry.
Hence at most one accepted lower-category vector per product
clique, weighted sum ≤product(q_i/2). Overall actual density
≤2^(1-n), no restriction on category language/state graph.
This is CARRY-FREE PRESELECTION (all accepted APs must have all
carries zero), NOT a no-AP condition before score.

Robust extension: A^- words whose full coordinate perturbation
cube {-2,-1,0,1,2}^n lies in A, including legal digit boundaries.
For two distinct robust W,V with same top digit and near-half
pair differences per lower coordinate, set c_next as sign,
e_i=2(W_i-V_i)-B_i*c_next ∈{-1,0,1},
x_i=W_i-c_i-e_i, y_i=V_i,z_i=W_i. Then x∈A by robustness,
exact carry equation, terminal zero, proper AP with nonzero carry.
Same weighted cover gives |A^-|/product B_i≤2^(1-n).
For disjoint union of axis-aligned integer interval boxes with
all side lengths ≥L>4, erode two at each end per side;
|A^-| ≥ (1-4/L)^n |A|. Thus overall density ≤
2^(1-n)/(1-4/L)^n, asymptotic per-digit ≤1/2+o(1) as L→infinity.
Covers deterministic path boxes from disjoint contiguous digit
transition intervals; state-independent, mixed radices,
nonuniform widths. Does not apply to arbitrary thin partial
subfibres, overlapping-box erosion without further proof,
or score-aware constructions that permit carries before
final score. A squared norm can eliminate remaining
coordinatewise APs by strict convexity, but these thick gates
cannot certify preselection entropy cost <1 bit/digit.
No global bound, no priority claim.

## Exact evidence
verify.py independent exact enumerator and controls:
8-state reachable certificate and direct brute words n≤13;
all-state counts n≤24 and recurrence; exact restricted spectral
classification; 81585 coarse carry checks incl L=2 boundary,
84 actual carried AP realizations, 10415 product fractional-cover
checks, 26690 robust adjustment witnesses. AMS proof compiled.
ThickCarry.lean proves seven exact components: fine residual
range, L≥3 coarse iff, robust adjustment, L2 negative control,
root lower/upper/above-sqrt2 rational comparisons. Three standard
axioms only, other four axiom-free. Build and independent fresh leanchecker both exit0. No full Lean proof of
fractional cover or graph enumeration.
Prior local carry gate: Dot-4c-DFlow-State-Width-2026-12-25
SHA256SUMS 0dd336b151a609bb7af457d5bab7ae5c216dd612bb5769b32cfdecaf5d10336b.
Private exploratory search.py / carry-search.py / block-search.py
and logs are not the exact optimum evidence; final packet binds
the independent exact verify.py, not the numerical ranking.
