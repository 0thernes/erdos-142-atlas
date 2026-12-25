# Sharp universal histogram-score support bound, ordinary integer radix

25 December 2026 UTC. Scoped mathematical research and verification. No external novelty/record claim.

For every integer base B≥2 and fixed digit support S, if every fibre of a histogram-dependent score must be AP-free at every length, the support has size at most ceil(B/2). This is sharp via the lower half interval and the squared-digit norm. The negative direction is independent of score codomain and even applies to nonlinear functions of the complete histogram (including arbitrary abelian, vector or symbolic additive scores).

* Even B: any larger support contains an antipodal pair a,b and an adjacent pair u,v. The four-digit words (b,u,a,v), (a,v,b,u), (b,v,a,u) have identical multiset and second differences (B,-1,-B,1). They form an actual integer AP, not only a modular progression; all longer words can be padded identically.
* Odd B: above half, each digit is midpoint of a proper modular AP over S. Choose two endpoints per midpoint, then a closed strongly connected class C. Principal cofactors of its outdegree-two Laplacian count rooted edge selections, with 1≤t_y≤2^(s-1), s=|C|. The adjugate gives stationary integer balance. Numeric second differences are ±B or 0, so positive and negative carry counts match. Attach paired adjacent return edges and append an endpoint-swapped copy to obtain a proper integer AP with identical histograms in length ≤4s2^(s-1).
* This proves adversarial existence, not density of contaminated fibres or failure of a particular selected score bin. For odd growing B, the finite witness threshold may exceed the word length. Position-dependent scores, arbitrary partial fibres and unions of selected fibres remain outside the theorem. No unrestricted 4c bound is established.

## Reproduce
Run from this folder:
- py -3.12 -B verify.py
- lean +leanprover/lean4:v4.36.0 -o UniversalCarryScore.olean UniversalCarryScore.lean
- Set LEAN_PATH to this directory; elan run leanprover/lean4:v4.36.0 leanchecker --fresh UniversalCarryScore
- tectonic --keep-logs paper.tex

Exact checker passed 34,902 dense even supports (B=2..16), 3,108 dense odd supports (B=3..13), 132 seeded dense odd/composite samples (B up to 97), 2,080 short odd templates, 2,679 coordinate norm controls and one corrupt-trade rejection. Independent rational stationary solve agrees with all exact Bareiss principal cofactors; for closed classes s≤8 the cofactors also agree with exhaustive rooted-tree selections. There were 3,180 direct integer odd AP replays (length≤2500); other 60 odd witnesses checked exactly by run-length carry and histogram certificates, without materializing gigantic integers. Largest length observed 48,369,786; largest closed class 33. These finite checks are evidence alongside the general paper proof, not a proof from sampling.

Nine Lean arithmetic declarations compile and independent fresh checker exits 0; standard axioms only. They prove the explicit even/odd trades, carry return and label balance, endpoint swap, narrow digit bound, zero carry, and norm identity. The stationary graph and universal-fibre theorem are ordinary mathematical proofs, not claimed Lean-formalized in entirety. Tectonic exits 0 with no TeX warnings (machine Fontconfig configuration notice only).
