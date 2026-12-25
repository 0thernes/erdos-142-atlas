# C07 boundary-aware adjacent marked continuum certificate

Actual rational primitive-cell crossing from the preceding source-faithful marked-chamber packet. Source and profile pinned by SHA256 in each certificate. Same rate lambda=.580518527690, marked interval 7, class 0 (=class 1 there). No global coefficient, no full marked interval closure, no fresh Lean claim for this second proof packet.

Let t* = 4046525/1207959552. On each of the two adjacent closed intervals

- [41880124403/12503589322752, t*]
- [t*, 41886262259/12503589322752]

the source conservative expression Ghat(t)-lambda H0(t) is uniformly strictly greater than 1/100000000. The exact lower fractions in boundary-certificate.json are obtained by ratio of positive Bernstein coefficient extrema, with approximate lower bounds 1.009814119e-8 and 1.009840599e-8 respectively.

An actual primitive-cell crossing occurs at t*. The weak guard polynomial from the left is -5455872+5455872*z, Bernstein coefficients [-5455872,0], negative for 0<z<1 and zero at z=1. From the right it is 681984*z, Bernstein coefficients [0,681984], positive for 0<z<1 and zero at z=0. The checker permits weak Bernstein signs only for comparison numerators (these are strict in the open interior), never for division denominator guards. Each branch is valid throughout its interior. At each endpoint both evaluated rational expression and original exact Fraction source evaluation agree. The left and right expressions at t* are byte-exact identical rational values. Therefore the crossing point is included by direct source equality, not inferred from nearby samples or a silent choice of floor. Continuity of the P/H/J primitives also follows from the source accumulation recurrences, but direct endpoint equality obviates reliance on an unformalized general continuity theorem at this crossing.

The analytic lower-envelope inequality still has the original pinned proof's scope; the exact source expression at t* uses precisely the source's own floor/primitive evaluation. No numerical approximation or off-graph model is substituted, and the source lower bound is evaluated at the crossing itself. This does not independently formalize the source proof of the lower-envelope inequality or transfer it to physical volume.

Independent standard-library replay validates 1,480 guard polynomials per side and 4,084 coefficient identities per side; exactly one weak-only guard polynomial in each side, six exact source point polynomial identities, the shared endpoint equality, and both exact uniform lower bounds. The source evaluation made 8,656 rational sign checks, 5,503 division checks and 192 primitive-cell checks per side. Wider right candidates failed another actual guard (not a negative residual), so no uncovered intervals are silently filled in.

## Scaling strategy

1. Event-aware adaptive cover: lift one t chart to rational functions; extract failure polynomial and its actual source guard, isolate roots with exact rational algebra or Sturm sequences, then split at event points. For rational roots use one-sided guards plus exact source endpoint equality as shown here. For irrational roots use algebraic endpoint comparison or certified rational isolators and a rigorous bound across slivers; never mark a sliver covered merely by endpoints.
2. Branch topology caching: record which argument/cell each evaluator expression uses; reuse source expression DAG and cumulative primitive tables. Recompute only cells affected when crossing one event.
3. Certificate compression: normalize each sign polynomial by nonzero rational scalar, preserve the sign orientation, deduplicate in a shared polynomial dictionary, store exact power coefficients once and reconstruct Bernstein rows deterministically, with per-chamber ordered hash references and final residuals. The inverse-basis independent verifier remains mandatory. A replayable certificate should not require storing every repeated arithmetic guard separately.
4. Coverage ledger: include disjoint intervals, exact endpoint values and adjacency, count confirmed versus unresolved slivers, then require all marked/pre-marked/ordinary states plus actual volume-transfer premises before any C07 closure claim.

Reproduce python verify_boundary.py path/to/base_profile.json with Python 3.14 / SymPy 1.14, exact pinned source and publicly available profile. Run independent_check.py with Python standard library; no private source PDFs or binaries included. No repository or publication changes.

Portable original profile: [v65 data/base_profile.json](https://github.com/0thernes/erdos-142-battlespace-campaign-v65/blob/67b940d126e6a5996c187634c2cc902e290dd00e/data/base_profile.json), Git blob 1e703edc44277d737a8cc444c5102e7552b23551. Exact SHA-256 checked independently. Only source link is included.
