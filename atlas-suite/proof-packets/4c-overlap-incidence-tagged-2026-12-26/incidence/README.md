# Exact finite incidence and alteration on correlated 3/4 digit supports

26 December 2026 UTC. Private finite experiments and constructive witness certificates. No new asymptotic upper bound for C4c, no global finite optimum claim, and no claim that the incidence gate below is proved. This packet instantiates the exact categorical hash alteration interface from the independently reviewed OverlappingHash-Rank packet (manifest 981738443eff893c12225239c87364007baa7112ecf324fe8998d8202f4f1b93).

## Actual parent family and specific conditional sub-2 target

Use even radix B≥2, n low-to-high digit positions. Let k=ceil(3B/4). Start with state even. At each position allow a digit in [0,k-1] if the preceding digit was even (or initial), and in [B-k,B-1] if preceding digit was odd. The next state is the parity of the current digit. These choices are genuinely state-dependent; they are not a product of fixed supports. Each state has exactly k outgoing digits. Distinct words encode distinct integers, so the entire accepted parent has k^n elements. Its ordinary (noncentered) square score sum_i digit_i^2 takes at most n(B-1)^2+1 integer values. Therefore the largest complete score shell has s≥k^n/[n(B-1)^2+1]. The same bound up to fixed constant is enough for near-largest shells.

Place such a shell in odd period P=2B^n-1; D=P-1. The absolute positional second difference for any x,y,z in [0,B^n) is ≤2(B^n-1)<P, so modular AP occurrence is ordinary. Because P odd, a nonzero step cannot repeat endpoints. Thus the count T of unordered ordinary AP triples (distinct endpoints, each midpoint uniquely determined) is an adequate edge list for preventing all forbidden cyclic APs for 1≤d≤D. Every orientation is covered by this one unordered edge.

For score hash modulus q, independently random position-specific unary symbol weights give expected retained count s/q and AP count T/q^3 (three distinct words independent). A deterministic choice and deletion therefore leaves ≥ceil(s/q-T/q^3) vertices, with max(0,...) if negative. A witness is explicit periodic D-safe, not merely existence of a score. Choose q=max(1,ceil(sqrt(2T/s))) to obtain s/(2q) lower bound.

Let a=log2(4/3), and B_n be nearest even integer to 2^(a*n/2) for n growing. Then log2 D = (a/2)n^2+o(n^2), with consecutive logarithmic scale ratios →1. Parent density loss satisfies
 log2(P/s) ≤ a*n+2log2 B_n+O(log n) = 2a*n+o(n).
The following is the **actual missing incidence hypothesis** for this family: there exist largest or constant-factor near-largest complete square-score shells along these dense scales with log2(max(1,T/s))=o(n). If proved, categorical score alteration adds only o(n) density loss and the canonical D-flow all-N extension would give
 C4c ≤ 2 sqrt(2 log2(4/3)) = 1.8221690355811533...
which is genuinely below 2, and below the current listed 4c bound. Neither the incidence hypothesis nor this conditional consequence's antecedent is established; finite improvements cannot justify the asymptotic step. If T/s instead grows exp(O(n)) the incidence cost changes the coefficient; if grows exp(Theta(n^2)), the gate fails dramatically. Establish actual asymptotic incidence, not a fit.

This correlated support is distinct from the naive high-coarse dilation of the T/U automaton and from an identical-position full interval shell. The basic Gamma 4-digit rectangle is excluded when B divisible by4, since its antipodal a,b have equal parity, second u,v adjacent have opposite parity, so at third position both a,b would have to lie in the intersection of the two state intervals, whose length is exactly B/2 and cannot contain an antipodal pair. This is an obstruction to that specific gadget, not to all APs; actual AP counts below are nonzero.

## Finite tests and actual witnesses

Independent histogram enumeration and raw integer replay at (B,n) =
(6,4),(8,4),(10,4),(12,4),(16,4),(20,4),(6,5),(8,5),(10,5),(6,6),(8,6).
Four parent supports per pair:
* full digit alphabet
* fixed bottom ceil(3B/4) interval
* actual parity-conditioned bottom/top state interval
* scattered support with each digit d satisfying d mod4 !=2.

For each parent, consider its five largest score shells (ties broken by score) and choose the largest certified integer lower bound among a small integer-modulus shortlist around sqrt(3T/s). This is a bounded candidate search, not asserted optimal. Compute actual T via all unordered distinct endpoint pairs. Then select exact explicit deterministic-seeded unary weight tables, target t, and remove every midpoint of a retained AP. The q=1 case simply removes every midpoint of parent APs. Independent verifier enumerates raw parent words, recomputes histogram, chosen score top-five membership, exact T, hash table, target and removed midpoint set, retained values, all endpoint pairs and padded-period condition. Baseline is the largest **ordinary square-score shell in the standard half-box** [0,ceil(B/2)-1]^n (carry-free), computed by integer convolution; it is not the optimal under arbitrary half-box methods, not global r3(N), and not a comparison to the known asymptotic coefficient.

All 44 explicit witnesses exceed this single finite baseline. Illustrative exact data:
- B=10,n=5 correlated parent s384, T138; categorical/deletion lower246; actual retained295; half-box max130.
- B=8,n=6 correlated s807,T499, q2; lower342, actual391, half-box max240.
- B=8,n=6 scattered s1200,T1108, q2; lower462, actual529, half-box max240.
- B=20,n=4 full shell s528,T256; lower272, actual375, half-box max150.
- B=8,n=6 full shell s3240,T42938; lower342, actual428, half-box max240.

Notice strong finite incidence growth for fixed radix8 full parent as n increases (T/s≈0.14,1.80,13.25 for n=4,5,6 chosen shells respectively); the state-dependent corresponding ratios are ≈0.024,0.120,0.618. This observation neither proves subexponential incidence nor rules it out on the requested growing-radix scales. No numerical extrapolation is used. Retained sizes are actual sets (witnesses.json), not only expected values.

Exact independent replay:44 cases,16,435 parent points,59,752 parent AP occurrences,1,052,375 retained endpoint pair checks; all witness values and hash/deletion counters checked, no cyclic wrap via padding. No Lean claim in this packet. The supporting hash theorem/Lean lemmas are in the preceding sealed packet.

## Reproduction

py -3.12 -B incidence.py (discovery and exact histogram/AP counts), py -3.12 -B construct.py (deterministic seeded witness search and finite validation), py -3.12 -B verify.py (independent exact raw-integer, histogram, hash and AP replay; runs also with -O). Explicit retained sets, parent shape, q, target and weight tables are in witnesses.json. All scope and no publication preserved.
