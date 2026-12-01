# Comparing finite intervals with bounded differences

**Evidence label `proof-checked`.** Fix a progression length $k\ge2$ and a cutoff $D\ge0$. Write $r_k(n)$ for the largest size of a subset of $[0,n)$ containing no nonconstant $k$-term progression. In the cutoff model only positive steps at most $D$ are forbidden. Suppose $a/b$ satisfies the atlas's rational limiting-density definition for this model. Then

$$
\frac{r_k(n)}{n+D}\;\le\;\frac{a}{b}\;\le\;\frac{r_k(m)}{m}
\qquad
(n+D>0,\quad 1\le m\le(k-1)(D+1)).
$$

Lean proves the cross-multiplied inequalities, with the ordinary interval definition of $r_k$ and the same Boolean-word density definition used by the frontier challenges. The denominator $b$ is positive by that definition. The paper's scale comparison supplies the underlying padding and partition arguments. The formal theorem also identifies the full range of window lengths for which the two progression tests agree on **every** word. [Formal theorem](CutoffWindow.lean) · [Interval maximum](IntervalMaximum.lean) · [Density specification](../lab/atlas_review_20261130/CutoffDensity.lean) · [Earlier scale-comparison argument](../SCALE_COMPARISON.md) · [Earlier three-term formal upper bound](../grok-dossier/lean-ci/proofs/GrokStatements.lean)

## Why the lower bound holds

Take an extremizer on $[0,n)$. Repeat its occupied sites with period $p=n+D$, leaving $D$ empty sites between consecutive copies. A step $d\le D$ starting at an occupied residue $x<n$ satisfies $x+d<p$. Thus an occupied progression cannot pass into the next copy. Within one copy it would be a progression in the original extremizer. A prefix of $q$ complete periods contains exactly $q\,r_k(n)$ occupied sites. Applying the upper half of the density specification at sufficiently large multiples of $p$ gives the left inequality. The Lean proof makes this argument with natural-number counts at arbitrary precision. [Padding and counting lemmas](CutoffWindow.lean)

## Why the upper window ends where it does

The first progression whose step exceeds $D$ has step $D+1$ and spans $(k-1)(D+1)+1$ sites including both endpoints. Every shorter window therefore contains only progressions visible to the cutoff test. Partition a long word into $m$-site blocks. Each block of an admissible word contains at most $r_k(m)$ occupied sites. At lengths divisible by $m$, apply this bound to the lower witnesses in the density specification. This gives the right inequality.

At the first larger length, occupy the sites $0,D+1,\ldots,(k-1)(D+1)$ and leave all others empty. The sites form an unrestricted progression and pass the cutoff test. They give the same obstruction in every longer interval. Sharpness here applies to agreement of the two predicates. Their maximum sizes can coincide even when their admissible sets differ. For $k=3$, $D=1$, $m=5$, the set $\{0,2,4\}$ separates the predicates, while $\{0,1,3,4\}$ attains size four in both models. Occupying all five sites creates a step-one triple. [Exact threshold and witness](CutoffWindow.lean)

## Scope and replay

Grok's separate construction proves convergence to a real density for triples at every $D\ge1$. Its sandwich uses upper windows through $2D+1$. The rational specification used here covers every $k\ge2$ and $D\ge0$, and permits one additional site at $k=3$. The assumptions and conclusions can therefore be compared directly. A local Lean 4.33.1 replay of the three Grok modules at `c2a0c04` checked all nine dependency revisions. The axiom reports for `GrokStmt.tendsto_beta`, `sandwich_lower` and `thm5_3` each list `propext`, `Classical.choice` and `Quot.sound`. [Real-density proof](../grok-dossier/lean-ci/proofs/GrokSandwichLower.lean) · [Pinned dependencies](../grok-dossier/lean-ci/lake-manifest.json)

The theorem assumes a rational value satisfying the given limiting-density specification. Existence of such a value, any specific cutoff optimum, slow variation and the unrestricted asymptotic formula each require additional arguments. The bounds in this note formalize a finite comparison. Worldwide priority for the exact formulation is unverified.

From the `lean/` directory, run

```sh
lake build CutoffWindow
lake env leanchecker CutoffWindow
lake env lean -DwarningAsError=true VerifyAxioms.lean
```

Lean 4.35.0 reports `propext` and `Quot.sound` for `short_window`, `window_threshold` and `padded_admissible`. The reports for `count_padded_periods`, `density_lower`, `density_upper` and `density_sandwich` additionally list `Classical.choice`. These declarations are independent of the open asymptotic assumption in the patched statement. [Recorded axiom output](../lab/out/lean_axioms.log)
