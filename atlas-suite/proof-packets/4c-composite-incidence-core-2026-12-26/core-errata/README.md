# Invariant core/adaptive approximation: scope clarifications

Original sealed packet Dot-4c-InvariantCore-2026-12-26, manifest d6a2732c44241959b312080efb377e3436c1d9bf0aeb316cca35d848c02bb704, unchanged.

Independent reviewer identified two general wording refinements.

1. The invariant image core preserves the full matrix spectral radius, but an arbitrary starting state of a reducible core may reach only a smaller spectral component. For the general claim choose a state reaching a maximal-spectral-radius strongly connected component. In the actual 3633-state construction, the explicit strictly positive uniform subeigenvector lower bound applies to every state, so the proved lower rate is available uniformly regardless of reducibility. The exact brackets and all-N construction are unchanged.

2. The adaptive approximation theorem certifies finite graph lower rates at least lambda0-O(maxcell), hence liminf of the attainable certified finite lower rates at least lambda0. If lambda0 is only a lower bound on a continuous source operator, this is not a claim that actual spectral radii converge exactly to lambda0, nor an upper bound. The approximation construction and inequalities are unchanged.

These are scope/wording clarifications, not numerical corrections. No original manifest file altered.
