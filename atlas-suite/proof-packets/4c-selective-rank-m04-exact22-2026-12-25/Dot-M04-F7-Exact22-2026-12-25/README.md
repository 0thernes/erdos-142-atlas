# Exact finite 5-AP extremal value in F_7^2

Independent research note, 25 December 2026. **Under the usual proper arithmetic progression definition (nonzero common difference), r_5(F_7^2)=22.** This is a finite field result, not an asymptotic integer result, no external priority claim, and no complete Lean proof yet.

## Lower bound, and the line formulation

Every 5-subset of an affine line over F_7 is a 5-term AP: the complement of any 5-subset consists of two distinct points a,b; their order can be chosen so those are the last two terms of a seven-term cyclic progression with step b-a. The first five terms are precisely the given subset. Hence a set is 5-AP-free iff each of the 56 affine lines contains at most four of its points.

Use the existing 22-point witness, in coordinates encoded 7x+y:
0,1,2,3,9,10,11,12,14,16,17,18,21,26,28,29,32,33,44,45,46,48.
This is the witness from the local M04 diagnostic fixture (SHA256 a0deb5555cfb4c56483b955a6c489fd1e4736f8a45ff7f9d06ab083485a411f8). The verifier independently enumerates all 56 lines and 1176 distinct five-AP subsets in two ways and checks the witness maximum line occupancy 4.

## Upper bound: contradiction for cardinality 23

It suffices to contradict a 23-element set S with at most four points on any line; all larger sets would contain a 23-element subset.

For any point p in S, there are eight affine lines through p, partitioning S minus p into eight disjoint subsets. Each line has at most three other points. The total number of other points is 22, so the sum of the eight deficits from three equals 24-22=2. In particular every line containing a point of S has occupancy at least two. Let t_k denote the total number of affine lines of occupancy k, for k=2,3,4. Summing point-line incidences gives

  2 t_2 + 3 t_3 + 4 t_4 = 8*23 = 184.

Summing the deficits over all p gives

  4 t_2 + 3 t_3 = 2*23 = 46.

The second equation implies t_2 ≡ 1 mod 3 and t_2 ≤ 11, so t_2 is in {1,4,7,10}. The first equation gives integral t_4 only for t_2=1 (t_3=14,t_4=35) or t_2=7 (t_3=6,t_4=38).

In each parallel direction the seven lines partition S, so the number of 3-point lines is odd, hence at least one. Eight directions require t_3≥8, eliminating t_2=7. Therefore t_2=1,t_3=14.

For each direction let (a,b,c,e) count lines with 2,3,4,0 points respectively. Nonnegativity, a+b+c+e=7 and 2a+3b+4c=23 give exactly:

 A=(0,1,5,1), B=(0,5,2,0), C=(1,3,3,0), D=(2,1,4,0).

Across eight directions, total a=1 forces exactly one type C and no type D. Let the number of type B directions be k; the other 7-k directions are type A. Total b=3+5k+(7-k)=10+4k=14, so k=1. There are exactly six type A directions, giving six empty affine lines, each in a distinct direction.

Their union lies in the complement of S and has at least 6*7 - C(6,2)=27 points by the first two inclusion-exclusion terms: six nonparallel affine lines each have seven points, every distinct pair meets in exactly one point. But |F_7^2 minus S|=49-23=26, contradiction.

Thus every 5-AP-free set has at most 22 points. The witness gives equality.

The proof does not depend on a SAT outcome, heuristic search, floating point, or unproved analytic premise. The exact finite verifier checks incidence properties, line/AP equivalence, witness, feasible arithmetic types, and the nonparallel empty-line obstruction. The analytic combinatorial incidence argument is the proof, not exhaustive search of all 23-subsets.

## Prior literature and proof status

The numerical value is already a consequence of known projective-plane arc results, not a new record. Bouyukliev, Cheon, Maruta and Okazaki, *On the (29,5)-Arcs in PG(2,7) and Some Generalized Arcs in PG(2,q)*, Mathematics 8 (2020), 320, Table 1, explicitly list maximum projective (n,4)-arc size m_4(2,7)=22: https://www.mdpi.com/2227-7390/8/3/320 . Their reference 6 is Hill and Love, *On the (22,4)-arcs in PG(2,7) and related codes*, Discrete Mathematics 266 (2003), 253–261, DOI 10.1016/S0012-365X(02)00812-9: https://www.sciencedirect.com/science/article/pii/S0012365X02008129 . Since every affine arc embeds in PG(2,7) with the line at infinity empty, projective upper 22 implies affine upper 22. The existing local explicit 22 witness supplies the affine lower bound. This packet records an independent short elementary affine incidence proof and exact replay, without any claim that the proof technique or numerical value is novel.

Five abstract integer arithmetic helper lemmas in F7Exact22.lean compiled in Lean4.36.0 and fresh kernel replay returned exit0. Four rely only on standard Lean axioms propext, Classical.choice, Quot.sound; final numerical contradiction uses propext and Quot.sound. The full affine geometry/incidence theorem and lower witness equivalence are analytic/Python-exact, NOT end-to-end Lean. No SAT proof was needed; bounded exploratory SAT returned undecided and is not used.

Portable replay extracts ONLY the author-provided explicit 22 integer coordinates from the source diagnostic fixture; original fixture SHA-256 verified, not redistributed. witness22.json is the portable witness, exact SHA-256 2581857c59ba0e57568a096ad438e2e33393766f48e143990f2dc8a53c41231e. Prior literature table rechecked: Mathematics 2020, 8(3), 320 Table 1 gives m_4(2,7)=22 and cites Hill–Love 2003 for projective arcs. This remains a known numerical value, independent elementary affine proof and finite replay.
