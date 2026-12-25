# B23 / M27: exact intersection of SA2 and moment-matrix PSD for regular finite-group progressions

**Private scoped closure; 25 December 2026 UTC.** This does not solve M03/M04 integer asymptotics, Erdős #142, nor any full higher-degree SOS hierarchy. No external submission, new GitHub repository or priority claim.

## Exact formal statement

Use the definitions `Wave8Apex.IsKRegular`, `SA2Feasible` and `IsLasserre1PSD` in [Wave107, immutable commit 6cce9ab00295e10af274169f1ddad9408330c025](https://github.com/0thernes/erdos-142-kelleymeka-f5-gt12-nilbohr-allk-sa2-lasserre-and-shannon-1mod4/blob/6cce9ab00295e10af274169f1ddad9408330c025/Wave8Apex/AllKSA2LasserreAnd5APExtremals.lean). Let `G` be the specified finite abelian group of order N; assume integers k≥3, N>k, and each j∈{1,...,k−1} acts bijectively by multiplication on G. Optimize the normalized objective Σ_v x(v)/d among integer-scaled (d>0,x,y) satisfying **all** the source SA2 constraints (including both positive and negative AP lifts, pair constraints) **and** arbitrary integer moment-quadratic tests. This exact conjunction has value

```
min( N (k−1)^2/(k²−k+1), ((k−2)N+1)/(k−1) ).
```

`GeneralIntersection.lean` explicitly exposes the matching upper and attainable equality, separately for N≤k²−k+1 (`DotB23.intersection_low_exact`) and N≥k²−k+1 (`DotB23.intersection_high_exact`). At equality of the regime boundaries both theorems hold. Existing Wave107 upper bounds are imported with their strict premises; the new work establishes intersection feasibility of the optimizers. Its scope differs from the older R368 design result (`Lasserre1Feasible` in pinned 416486b01fa50e87ffe1b598c9950ddb176c395f omitted some SA2 constraints); no claim is made that the mathematical technique is new in the literature.

## Certificate construction

Write a=k−1, b=k−2, D=a²+a+1, m=bN+1. Use constant one-point marginal p and q off-diagonal, y(v,v)=p. Source SA2 optimizer is (d,p,q)=(D,a²,ba). Its moment matrix is PSD precisely in the low regime as verified by the sufficient criterion below and existing strict refutation above the crossing. For N≥D set (d,p,q)=(a³N, ma²,mba). Because d−mD=N−D≥0, it remains full SA2 feasible by `sa2_scale_raise`: multiply all one/two-point numerators by m>0 and increase denominator from mD to d (negative lifts and pair inclusion only become easier). `equicorr_psd` proves the sufficient determinant criterion d>0, p≥q, Np²≤d(Nq+p−q) for all integer test vectors. This follows by decomposing N d times the quadratic form into a square plus two nonnegative terms, using Cauchy-Schwarz. For low witness the determinant difference equals a(D−N); for high witness it is zero. Objective is exactly the source upper bound in each regime. `crossing_identity` identifies the signed difference N−D of cross-multiplied values, hence the exact transition and strict gap above.

Concrete k=4 checks:

| Domain | SA2 | SA2 ∩ PSD | Gap | Witness (d,p,q) |
|---|---:|---:|---:|---|
| Z/13Z | 9 | 9 | 0 | (13,9,6) |
| Z/17Z | 153/13 | 35/3 | 4/39 | (153,105,70) |

`Intersection.lean` also proves source-model SA2 optimum and PSD rejection of the literal symmetric SA2 optimizer on Z17. `replay.py` independently checks all 13,304 positive/negative lifted constraints, exact PSD determinants, a negative integer test giving −2652 for rejected SA2 witness, a corrupt off-diagonal negative control, and enumerates all 139,264 subsets of both domains. Separate Python-only integral extrema 6 and 8 have explicit witnesses; not claimed Lean-formalized here. `general-replay.py` checks 188,012 scalar parameter instances of the box/lift/determinant/objective identities including 94 threshold equalities; these do not assert availability of k-regular groups for arbitrary (N,k). The actual theorem includes regularity as a hypothesis.

## Reproduction and status

Lean 4.36.0 (zero Mathlib). `Intersection.lean` and `GeneralIntersection.lean` elaborated with pinned previously freshly built and replayed `Core` and `AllKSA2LasserreAnd5APExtremals` `.olean` files; `replay.json` confirms their source bytes, Git blob and `.olean` SHA-256. `build.log` and `general-build.log` contain 22 named axiom reports (4 axiom-free, remaining only subsets of propext/Classical.choice/Quot.sound), no sorryAx/native_decide. `Intersection.lean` fresh kernel checker completed exit 0; `GeneralIntersection.lean` also completed a fresh kernel checker exit 0. The output file `SHA256SUMS` binds this private packet. Prior source authors, names, and scopes preserved.

This is an exact “close” of this defined relaxation optimization for all k-regular G, not an unconditional finite-set integrality gap theorem for arbitrary hypergraphs, all Lasserre levels or an asymptotic transfer to the integers. The proved constant-fraction relaxation optimum is a useful obstruction: neither SA2 nor this conjunction's upper bound alone gives an o(N) bound.
