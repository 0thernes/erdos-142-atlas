# Pre-registration - Erdos #142 Atlas

This file records, in advance, what the atlas's computational programs are allowed to
claim and what would count as a refutation. It exists because the standard asks for
pre-registration (B32) and because the atlas's hardest methodological error has been
over-reading a small-D fit.

## Pre-registered claims

1. **The bounded-difference density is exactly computable.** For a fixed k and D,
   beta_k(D) is the maximum cycle mean of a finite constraint graph, hence rational, and
   is certified by a potential certificate plus an explicit periodic witness.
   *Refuted by:* a rational value that a certified witness of that density cannot
   reproduce, or a potential that fails on any edge.
2. **The D-flow is non-increasing in D.** *Refuted by:* a computed beta_k(D) >
   beta_k(D+1).
3. **The sandwich holds.** beta_k(D) <= delta(L_D) <= (1 + D/L_D) beta_k(D).
   *Refuted by:* a computed violation at any D.
4. **The 54/202 lattice.** Among the 256 subsets of {1,...,8}, exactly 54 have density
   exactly 4/9 and 202 exceed it. *Refuted by:* a recomputed family count that differs.
5. **The minimal and maximal frontier lists.** 13 inclusion-minimal families at 4/9 and
   19 maximal families above it. *Refuted by:* a recomputed list that differs.
6. **The Roth-escape dichotomy (bounded).** For 1 <= D <= 16, exactly one cutoff (D = 12)
   has an extremizer that is not 3-term-progression-free. *Refuted by:* a fully
   progression-free residue set of density above the recorded optimum at any cutoff in
   range, or a certified extremizer for D = 12 that is progression-free.

## What is explicitly NOT claimed

- Any asymptotic formula for r_k(N).
- Any extrapolation of a small-D fit to an exponent.
- Any claim about cutoffs beyond the computed range.
- Any claim that a bounded-period witness search determines an exact value.

## Change control

A claim may be added to this file only BEFORE the computation that would test it is run.
A claim added afterwards is recorded in FINDINGS.tsv with the label conjecture and the date
it was first written, and the merge log records the order.
