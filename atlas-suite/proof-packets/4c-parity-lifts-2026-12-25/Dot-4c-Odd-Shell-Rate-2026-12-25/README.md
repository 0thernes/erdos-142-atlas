# Odd-shell cyclic score construction and exact rate limitation
25 December 2026 UTC. Private research audit. See paper.tex / paper.pdf
for the complete mathematical proof and scope.

**New scoped fact:** all six specific repaired B15 shells are odd-score
shells, hence every one of their 25,877 block values is odd. Odd radix
M=15^6 forces every integer or cyclic AP on their union power to have
zero carry at every block boundary (including terminal carry).
Selecting one exact sum of block squares makes every coordinatewise AP
trivial by strict convexity. Unlike the previous gadget relaxation, the
selected fibers are genuinely cyclic AP-free at all lengths.
No individual shell cap proof is needed.

- Full union rate exactly 25877 per block and largest fiber bound
  3*25877^n/[4(4*s*ceil(sqrt(n))+1)], s=4632427911782.
  This is a rigorous existence bound, not an explicit materialized
  largest fiber. Bound exceeds the pure 4406^n comparator from n=19
  in the exact tested first-crossing calculation. Fixed-base exponent
  0.6253644422920276 versus 0.5164061412122987.
- Any complete histogram also has a genuine cyclic cap of density
  at least 3/[4(4*sH*ceil(sqrt(n))+1)] with sH=4821703384383,
  the largest per-shell ceiling standard deviation from result.json.
  Combining the previous arbitrary partial-cell gadget bound with
  this lower bound: when minority count tends to infinity, the
  optimal selection density tends to 0 but loses at most O(log n)
  log-cardinality. In particular no exponential loss is forced by
  the actual fixed-shell AP hypergraph.
- For natural full Hill112 odd-score lift at odd B=3m (odd m),
  exact count (112*m^6-32)/2 from normalized tag imbalance 32.
  The parity guard applies at the radix B^6 and at all block lengths,
  but the block-square score has B^12 range. Fraction tends to 56/729,
  inferior to unrestricted odd-block alphabet fraction 1/2.
  No growing-base improvement follows. The full odd block alphabet
  of this fixed M would provide an exponent around 0.95734. Ordinary
  same-parity digits / strict convexity are elementary, not a new
  general method or priority claim.

Source pins:
- ../Dot-4c-Complete-Histogram-2026-12-25/shells.json,
  SHA256 8f8f3a0e77716cc3040cebf7180692489d808fbf55100a1c02e3822c93e903b2.
- ../Dot-4c-Hill112-Lift-2026-12-25/hill112.matrix,
  SHA256 151152e642c7305677cb2a419a241972cb47ca6e0487fb831cfcc0e8293f1310.
  Primary generator attributed to Yves Edel,
  https://www.yvesedel.de/Matritzen/CAPs/details/(112,6,3).html
- Previous mixed-histogram proof ../Dot-4c-Partial-Cell-Coupling-2026-12-25/README.md.

Replay: Python 3.12 verify.py checks exact 25,877 parity/digit/score
identities, exact rational variances, gcd of odd-square differences,
26,820 tiny exhaustive modular pairs across odd bases 3,5,7,9, even-base
negative control, exact first-crossing bound, normalized 112-cap and
eight exact Hill odd-score counts using independently computed per-tag
parity-pattern counts. No float comparison is a proof premise.
Ordinary, not independent Lean formalization of numerical shell lists.
Lean4.36.0 OddShell.lean proves the arbitrary-base parity elimination,
recursive cyclic coordinatewise midpoint, squared-score endpoint
uniqueness and terminal multiplier zero. The analytic concentration
bound and strict-convexity-general theorem are in paper.tex, not Lean.
The named axiom audit reports only Lean standard axioms.

Build:
lean +leanprover/lean4:v4.36.0 -o OddShell.olean OddShell.lean
set LEAN_PATH to this directory, then
leanchecker +leanprover/lean4:v4.36.0 --fresh OddShell
tectonic --keep-logs paper.tex

No GitHub or atlas changes; no global 4c bound or exact determination.
