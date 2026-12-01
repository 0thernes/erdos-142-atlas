# How much history does the four-term transition need?

**Proof status** `proof-checked`. For every positive cutoff $D$, the last
$3D$ sites suffice to decide whether appending a one after a positive gap
introduces a four-term arithmetic progression of common difference at most
$D$. For each $D$, there are two admissible words ending in a one that
agree on their last $3D-1$ sites and give opposite decisions for the same
gap. The sharpness assertion concerns the length of a contiguous suffix.
The minimum number of states in an arbitrary encoding remains a separate
question. [Lean source](../../lean/GapHistory.lean)

## The extension criterion

Let $w$ be a finite Boolean word and write $H(a)$ when the site of age
$a$ in $w$ is occupied. Age zero denotes the last site. An age beyond
the beginning of the word is empty. A gap $g\ge 1$ appends $g-1$ zeros
and a one. Every progression newly created by this operation ends at the
new one. Its step $d$ satisfies $g\le d\le D$, and its three older
sites have ages $d-g,2d-g,3d-g$ in $w$. Thus the extended word is
admissible exactly when $w$ is admissible and each such triple of ages
has at least one empty site. This includes empty input words, $D=0$,
and gaps larger than the cutoff. The theorem `admissible_appendGap` uses
the atlas definition `CutoffDensity.Admissible` on both sides.

The greatest possible old age is $3D-1$, attained at $g=1,d=D$.
Theorem `permits_congr` proves that agreement on the retained ages
preserves the gap decision. Theorem `successor_trim` proves that shifting
and truncating the retained history produces the same retained successor as
shifting the full history. Theorem `permits_candidates` identifies the
native checker's three lookups at $a,2a+g,3a+2g$ by setting $a=d-g$.
[Native transition](../../neon4-dossier/tsotchke-bridge/prefix_k5_and_k4d22.cpp)
and [explicit-coordinate verifier](../../grok-dossier/lab/prefix_cert/verify_dump.cpp).

## A pair forcing the oldest retained site

Use zero-based coordinates in two words of length $3D$. Occupy
$\{0,D,2D,3D-1\}$ in the first word and remove site zero in the
second. The theorem `one_less_age_insufficient` proves that both words
are admissible for every $D\ge 1$, including coincident entries in the
displayed set when $D=1$. Appending one more occupied site at $3D$
completes the progression $0,D,2D,3D$ in the first word. The second
extension is admissible.

For $D=22$, the two old supports are $\{0,22,44,65\}$ and
$\{22,44,65\}$. The new site is 66. A checker retaining only 65 sites
cannot distinguish the inputs. The existing 66-site layout includes age
65 in its high machine word.

## Reproduction

The Lake default build includes `GapHistory`. From the `lean` directory run

~~~sh
lake build GapHistory --wfail
lake env leanchecker GapHistory
~~~

Seven public theorem reports list `propext` and `Quot.sound`. The finite
sharpness example additionally lists `Classical.choice`. The universal
results address transition semantics. The global upper bound also depends
on the labelled graph, its initial state and its potential inequalities.
[Certificate and replay](README.md)

**Native regression evidence** `computer-assisted`. The replay calls the
existing C++ function and compares each answer with an independent search
in interval coordinates. It covers all eleven-bit histories ending in a one
for cutoffs 0 through 6 and gaps 1 through 8, and every subset of three
candidate predecessor sites through cutoff 42. The combined runs give
163,296 matching decisions. From the repository root run

~~~sh
g++ -std=c++20 -O2 lab/cutoff22-23-55/gap_history_check.cpp -o gap_history_check
./gap_history_check
~~~
