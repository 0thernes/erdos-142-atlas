# r₃(212) ∈ {43, 44} — time-boxed SAT attempt (Grok lane, round 4)

`gen_cnf.py N T bfile out.cnf` encodes "a 3-AP-free S ⊆ [1, N] with |S| ≥ T" with exact order-encoded
prefix counters, the interval bounds |S ∩ [i+1, j]| ≤ r₃(j−i) for every proper sub-interval (values from
OEIS A003002, `../bA003002.txt`), and a reflection symmetry break.

Calibration with kissat (box, 30 Nov 2026 PT): N=100: T=27 SAT, T=28 UNSAT; N=150: T=35 SAT, T=36 UNSAT
(r₃(100)=27, r₃(150)=35). N=211, T=43 (known SAT) did not finish within the interactive window.

Observation (exact, from the b-file): min over 1 ≤ a ≤ 211 of r₃(a) + r₃(212−a) is 44, attained only at
a = 1 and a = 211, so the split bound cannot decide r₃(212). Status of r₃(212): **open** (unchanged).
