# Position-dependent digit scores and carry potentials: Hill112 negative gate

Private research increment, 25 December 2026. No public changes, no new 4c value, no priority claim. Source matrix and normalization identical to Dot-4c-Hill112-Lift-2026-12-25; SHA256 151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310.

## Actual result

At B=3 inspect the full 112-word residue lift of natural Hill112 and 32 deterministic sampled affine transforms (translations/permutations, 16 samples with four invertible shears each). All 33 caps independently pass ordered pair cap checks. For every orientation:

1. Exact one-edge witness rules out positive weighted quadratic strict-margin inequality with arbitrary signed carry potential. Each such witness is a live self-loop with every squared-coordinate difference negative.
2. Stronger: two exact opposite live transition feature vectors sum to zero. No choice of six **signed or positive** real weights and arbitrary real potentials on the three carry states can make all nontrivial live transitions strictly positive, or all strictly negative. This is an exact integer dual certificate, not a numerical LP infeasibility assertion. The fallback LP was unnecessary for these samples.
3. Stronger still: a genuine three-block 18-digit proper integer AP returns its carry to zero and all three global words have the same digit multiset separately at each of six corresponding coordinate positions across their three blocks. Hence every additive score of form sum over blocks j and coordinate i of f_i(digit_{j,i}) is equal on that AP, even if f_i is nonlinear, signed, selected by optimization, or differs at each coordinate i. This defeats the full tensor score-fiber model with fixed block-periodic position scores for these 33 explicit orientations, not merely a sufficient monotonicity test.

17/33 selected three-block APs admit symbolic digit-affine lifts with independent slopes per coordinate i (natural orientation plus 16 transformed samples). For those 17, the same full tensor obstruction applies at every integer B=3+6n, n≥0, with unchanged cap tags. The other 16 particular witness cycles did not lift under this slope search; that is not a proof no other cycle could lift there. No affine-universal result.

A separate bounded B9 direct pair-midpoint search uses 112 concrete valid words from the natural lifted cap (one chosen word per original tag), not the whole B9 lift of 81,648 words. Exact cycle 0→−1→1→0 found among those words, with integer values 220155529347406, 208715755627486, 197275981907566. Their three scores agree for every position-periodic additive f_i by exact per-coordinate multiset equality. The independent verifier checks these actual digits and carries.

## Mathematical scope and certificate

For block words x,y,z, read digits least significant first and let c,c' be signed carries in {-1,0,1}. The exact block transition is

    E_B(x)+E_B(z)+c−2E_B(y)=B^6 c'.

Let Delta_i=x_i^2+z_i^2−2y_i^2; the feature vector is the six Delta_i followed by the differences of indicators for carry states −1,+1 between c and c'. Set phi(0)=0 since potentials are determined only up to an additive constant. A proposed sufficient per-block score inequality is

    sum_i w_i Delta_i + phi(c)−phi(c') > 0

for every nontrivial live transition (trivial 0→0 equal-word transitions contribute zero). A path returning to carry0 telescopes the potential; a proper AP would then have positive second difference and cannot have all three scores equal. A live transition has incoming carry reachable from 0 and outgoing carry can reach 0. Our actual 3-block cycle through 0,−1,+1,0 establishes all three carry states live in every orientation. The two-vector exact dual sum zero contradicts strict positivity for both transitions, even if weights are signed.

A failed strict-margin test does **not by itself** prove existence of an equal-score AP, so we independently search and verify actual cycles. Let X,Y,Z be concatenations in least-significant-first block order. For a 0→−1→+1→0 cycle, the transition identities telescope after multiplication by successive powers of B^6, giving E_B(X)+E_B(Z)=2E_B(Y). The actual three integers are distinct. Each within-block coordinate i has equal multiset of its digits across the three blocks of X,Y,Z, so every fixed per-coordinate scalar f_i gives equal contributions for all three. This proof also handles signed quadratic weights, telescoping carry potential, and any uniform choice of f_i.

### Parametric position-dependent map

For each liftable cycle at B0=3 choose the exact slope numerators s_i(d) in {0,1,2} given in liftable-fiber-cycles.json for each coordinate i=0,...,5 and digit value d=0,1,2. Transform every digit at coordinate i by

    D_i(B,d) = d + s_i(d)(B−3)/2 = d + 3n s_i(d),  B=3+6n.

For n≥0, the transformed digits stay in [0,B−1] and preserve their residue mod3. Each D_i is a common map for all blocks at coordinate i, hence preserves equality of the three coordinate-multisets across blocks. Since base3 proper integer words have different residue coordinates somewhere, residue preservation guarantees properness.

For each block transition the independent checker verifies the seven coefficients of the formal doubled polynomial

    2c−2B^6 c' + sum_i [2(x_i+z_i−2y_i)−3 b_i + B b_i] B^i,

where b_i=s_i(x_i)+s_i(z_i)−2s_i(y_i), all vanish. Thus every transition, not just the aggregate AP, is an identity at every B=3+6n. The internal carry path is also identical: b_i is twice the original next carry. Samples B=3,9,15,63,603,60003 are additionally replayed. The symbolic coefficient identities and digit bounds, not those finite tests, establish the infinite-base claim. The natural orientation is explicitly included.

## Limitations for the 2.033186/sub2 research target

This rules out protecting *all* fixed periodic additive-score classes of the full tensor residue lift for the natural Hill112 orientation at all B=3+6n, and analogous claims for the 16 affine samples. It does not rule out a selected clean shell, functions depending on block index or coupling multiple blocks, a restricted tag subset, other affine orientations, other residues or other digit embeddings. No deletion threshold for position-dependent scores follows from a single cycle per orientation. In particular, the earlier natural full-fiber identical-scalar-score obstruction with K≥92 is a separate family; do not combine it with this packet to claim all periodic scores are impossible after deleting ≤20 tags. No lower bound on global 4c coefficient follows. This is a negative construction gate.

## Reproduction and checks

weighted_search.py: exact unordered endpoint midpoint enumeration, live carry-state classification and signed potential feature vectors. SciPy and SymPy fallback may propose primal/dual candidates; all accepted results must replay exactly. First result natural plus 32 sampled orientations at B3: all direct integer duals, no numerical LP claim.

signed_search.py: opposite-vector certificate for arbitrary signed weights, all 33 exact.

fiber_cycles.py: full B3 transition search with endpoint-swapping allowed, per-coordinate histograms across 2 or 3 blocks. All 33 found 3-block APs, no claim of minimum block count; total 28 seconds.

lift_cycles.py: per-coordinate exact slope search and direct sample checks. 17 symbolic successes.

limited_base9.py: separate direct subset search, natural B9 (112 chosen words).

verify.py: stdlib-only independent verification; reconstruct tags and all 33 affine transformations, repeat cap test, independently count B3 transitions and distinct nontrivial feature vectors, exact primal-free dual checks, actual returning AP and per-coordinate multisets, all 17 symbolic coefficient arrays and samples, direct B9 witness; deliberate negative controls reject a wrong digit and incorrect slope. Ordinary and optimized verification exit0/0. No Lean result claimed. Source scripts and JSON certificates are manifest-bound and no public data modified.

    py -3.12 -B weighted_search.py 3 32
    py -3.12 -B signed_search.py 3 32
    py -3.12 -B fiber_cycles.py 3 32
    py -3.12 -B lift_cycles.py
    py -3.12 -B limited_base9.py
    py -3.12 -B -O verify.py
