# Carry-sensitive cross-position energy and exact duals
25 December 2026 UTC. Scoped research note.

Conditional construction: fixed Markov coarse interval graph,
base B=qL, L≥3. Allow nonzero AP carries. Normalized digit energy
G=sum(alpha_edge*x_i+beta_edge+gamma_edge*x_(i-1)*x_i), rational
fixed coefficients. Product graph reachable/co-reachable trim,
potential Φ and scalar K require each local ΔG_i−K c_next ≥
Φ(next)−Φ(prev)+ε·1_{c_next!=0} on limiting continuous prior/current
polygons; terminal potential≥initial=0. Local expression separately
affine on two polygons => exact vertex-pair linear constraints.
Cheap checksum ensures sum carries=0 exactly. Actual normalized
carry equation differs by entering carry/B. Project actual digit
triple to limiting polygon with at most1/B movement per coordinate,
only on affected edges; error O(#carries/B).
Add small positive common squared norm δΣx² for no-carry strictness;
negative quadratic error on carried edges ≤4δ#carries.
For rational ε>0, δ small, B sufficiently large, equal energy and
checksum give AP-free fibre, integer score range O(nB²) after fixed
denominator clearing. If graph rate λ/q>1/2, growing B and all-N
scale interpolation would improve classical coefficient. No such
input certified in tested classes.

Exact dual negative result for FIVE representative high-rate
Markov adjacency graphs: q3 band, full, directed cyclic + loops;
q4 band, cyclic 3/4 rows. Independent rational nonnegative
Farkas combinations of 39,38,44,71,70 valid rows sum exactly to
epsilon≤0 (zero RHS). dual.json binds sparse rows/multipliers,
dual-check.py independently regenerates reachable trim, vertices,
and all allowable LP constraints WITHOUT numpy/SciPy, checks row
membership, positivity and exact coefficient sums. This proves
no positive global carry margin in the stated affine/bilinear
score + potential LP for these graphs only. Not a result for
every Markov graph, arbitrary longer memory, nonlinear energies,
nonuniform partitions, score fibres or Gu torus height.

Exploratory floating LP no positive witness in q3 full tested
Markov adjacency class, q4 onward samples; direct affine/edge
affine/cross-bilinear/hybrid searches bounded, not mathematical
global infeasibility. Exact five duals supersede floating
diagnostics as proof objects.

AMS paper compiled; exact independent rational replay exit0.
No Lean full analytic claim. Primary Gu pinned source
https://github.com/FireflySentinel/optimization-constants-llm-experiment/blob/313f0c257094b1c48ebd01b0a9d8598ae73de5a9/behrend-constant/PROOF.md
Lemma3/§7 uses different fixed-d first-exception torus transfer;
not contradicted by these margin duals. No unrestricted 4c
bound or priority claim.
