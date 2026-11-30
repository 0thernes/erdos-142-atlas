# ADR 0001 - The bounded-difference flow is the computational laboratory

- **Status:** accepted, 2026-11-29
- **Context:** the atlas needed one object that is exact, rational, computable, and still
  near the asymptotics.
- **Decision:** the canonical laboratory is the bounded-difference density beta_k(D),
  computed as the maximum cycle mean of the constraint graph, with a potential
  certificate and an explicit periodic witness.
- **Consequences:**
  - Every number in the D-flow is a rational with a machine-checkable certificate.
  - The D-flow is not independent evidence for an N-flow conjecture: the sandwich makes
    the two equivalent by reformulation (FINDINGS GR26).
  - The laboratory's value is the certificate structure - periods, unique cycles,
    exceptional cutoffs - not the decay rate.
- **Alternatives rejected:** fitting an asymptotic to the small-D table (a pre-asymptotic
  shape, not an exponent); using the counting function alone (it says nothing about the
  extremal size).
