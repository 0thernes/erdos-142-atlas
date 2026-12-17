# Independent replay of the cutoff-19 to cutoff-26 plateau

**Lean verification and independent C++ replay.** The maximum limiting density of a set avoiding three-term arithmetic progressions at every positive integer step through $D$ is exactly $8/27$ for $19\le D\le26$. Neon supplied the original computation and period-27 word. This replay builds a separate integer upper-bound verifier and checks the published word through step 26. The bounded-step result leaves the unrestricted asymptotic in Erdős #142 open.

## Equality and uniqueness · 17 December 2026

**Update to CDXPL19.** The upper inequality formerly supplied by the external replay now has a Lean proof. The argument also determines every equality case. See the [four-page paper](../../papers/cutoff19-rigidity/Rigidity.pdf) and its [LaTeX source](../../papers/cutoff19-rigidity/Rigidity.tex).

At cutoff 19 a word has score $27|A|-8n=104$ precisely when $n=27q+14$ and its occupied sites are $0,1,3,4,9,10,12,13$ modulo 27. The interval starts at zero. There is exactly **one** maximizing set at each of these lengths for cutoffs 19 through 26. Periodic orbits with optimal limiting density answer a different question.

* [Cutoff19Tree](../../lean/Cutoff19Tree.lean) checks 32,269 positive-score states. Deleting nonpositive prefixes reduces the upper bound to strict prefixes. The sole peak key is 13851, which forces the last fourteen bits.
* [Cutoff19Rigidity](../../lean/Cutoff19Rigidity.lean) forces the preceding thirteen bits to vanish and strips the resulting block. Induction determines the entire word. The module also proves the sharp intercept, exact thresholds and limiting density.
* [Cutoff19Steps](../../lean/Cutoff19Steps.lean) allows any forbidden step set containing 1 through 19. The maximum at $27q+14$ stays $8(q+1)$ exactly when none of the steps $27t$ with $1\le t\le\lfloor q/2\rfloor$ is forbidden. Among ordinary cutoffs the identities hold for every $q$ precisely for $19\le D\le26$. At cutoff 18 a length-176 word has 57 sites. At cutoff 27 the length-68 optimizer from cutoff 19 is excluded.

Run from the repository root with Python 3.10 or later and the pinned Lean toolchain. The data comparison runs in memory. The Lake target builds its imports, including the larger generated table. Allow several minutes and substantial memory for that module.

~~~sh
python -B lab/neon_plateau_replay/generate_cutoff19.py --check
python -B lab/neon_plateau_replay/check_rigidity.py
cd lean
lake build Cutoff19Steps
lake env leanchecker --fresh Cutoff19Steps
~~~

For an optional second check of the 41-site search, install Python package `python-sat` with CaDiCaL 1.9.5 and run [check_rigidity.py](check_rigidity.py) with `--sat`. It blocks the entire site assignment independently of the auxiliary variables. The SAT run supplies a cross-check without a retained proof log. Lean proves the general statement without invoking the solver or the Python generator.

## One more site

The [second paper](../../papers/cutoff19-rigidity/SecondLayer.pdf) and its [LaTeX source](../../papers/cutoff19-rigidity/SecondLayer.tex) classify the next attainable score. For a set $A$ in an interval of length $n$, forbid three-term progressions with every step from 1 through 19. The score $27|A|-8n$ can equal 104 or 96, and can never lie strictly between them. Away from $n\equiv14\pmod{27}$ the sharp upper bound is 96.

At length $27q+15$, with any additional forbidden steps from 20 through 26, the maximum is $8(q+1)$. The table counts distinct sets on the labelled interval, including distinct reflections.

| Length | Maximum size | Neither 23 nor 26 forbidden | At least one of 23 and 26 forbidden |
|---|---:|---:|---:|
| 15 | 8 | 4 | 4 |
| 42 | 16 | 4 | 4 |
| 69 | 24 | 5 | 3 |
| 96 | 32 | 6 | 3 |
| $27q+15$, $q\ge2$ | $8(q+1)$ | $q+3$ | 3 |

The three persistent words put the extra zero on the left or right of the earlier unique word, or use a second periodic pattern. For $q\ge2$, the other $q$ words lengthen a single internal gap. Each then contains triples of both steps 23 and 26. At length 42 the only gap has no neighboring gap, so lengthening it is harmless.

* [The classification](../../lean/Cutoff19Layer.lean) proves an equivalence with maximization over all legal competitors, certifies a duplicate-free list, and counts it. [The sparse version](../../lean/Cutoff19LayerSparse.lean) permits arbitrary subsets of steps 20 through 26.
* [The arbitrary-step criterion](../../lean/Cutoff19LayerGeneral.lean) proves that the same maximum survives precisely when no forbidden step is $27t$ with $1\le 2t\le q$. This allows infinitely many extra forbidden steps. The [full multiplicity theorem](../../lean/Cutoff19LayerFull.lean) counts the surviving sets for every such choice of forbidden steps, including infinite ones.

### Why a fourth set can survive

For $q\ge2$, the [step spectrum](../../lean/Cutoff19LayerSpectrum.lean) of a word with one stretched gap consists of two groups. The first contains $27t+h$ for $1\le 2t\le q$ and $h\in\{-4,-1,0,1,2,5\}$. The second contains $27t+14$ for $t\ge1$ and $2t+1\le q$. In both groups $t$ is an integer. The only exception occurs when $q=2i+1$ and gap $i$ is stretched, numbering from zero. This word lacks step $27i+14$.

Suppose the optimal weight survives. If no forbidden step occurs in either group, all $q+3$ sets remain. If the intersection consists solely of the exceptional step, the three persistent words and the word with the central gap remain. Every other nonempty intersection leaves only the three persistent words. [Lean proof of the exception](../../lean/Cutoff19LayerExceptional.lean) · [Direct spectrum check](check_layer_spectra.py)

At length 96, the six maximizers for steps 1 through 19 each have 32 sites. Adding step 40 preserves all six, adding 41 alone leaves four, and adding 32 alone leaves three. Adding 27 alone lowers the optimal weight. The count formula makes no prediction about maximizers at the smaller weight.

Run from the repository root. The optional SAT command requires Python package `python-sat` with CaDiCaL 1.9.5. All other Python checks below use the standard library.

~~~sh
python -B lab/neon_plateau_replay/check_second_layer.py
python -B lab/neon_plateau_replay/check_layer_spectra.py --max-q 128
python -B lab/neon_plateau_replay/check_second_layer.py --sat
python -B lab/neon_plateau_replay/check_second_layer.py --long-sat
cd lean
lake build Cutoff19LayerFull
lake env leanchecker --fresh Cutoff19LayerFull
~~~

The first check exhausts all 32,768 words at length 15 and compares the predicted candidates with direct triple tests for all 128 choices of optional steps at each of four lengths. The second checks 8,644 candidate spectra through $q=128$. At each of 28 length and step combinations the SAT replay checks every predicted witness, blocks its primary variables, and asks whether any unlisted assignment of at least the target weight remains. The separate long-step run checks the four 96-site examples above. These solver runs retain no proof logs. Lean establishes the stated formal results independently.

## Reproduce the full C++ graph

From the repository root, run the following command with Git, Python 3 and a C++17 compiler available. The default compiler is **g++**. The **CXX** environment variable can specify another compatible compiler executable. A clone must contain the pinned Git object listed below.

~~~text
python -B lab/neon_plateau_replay/replay.py
~~~

The driver reads the recorded JSONL directly from its Git blob, compiles [audit.cpp](audit.cpp) with **-std=c++17 -O3** into a temporary directory, executes it and removes the executable. Its six output lines should match [the recorded transcript](transcript.txt). The replay was freshly compiled from the repository copy with MinGW-w64 GCC 16.1.0. The principal arrays together require less than 180 MB at their largest simultaneous allocation, excluding allocator and runtime overhead.

## What the checks prove

The C++ verifier enumerates every admissible 38-bit history, in lexicographic order, by appending bits. To append 1 it checks that no step $1\le d\le19$ has both earlier positions $d$ and $2d$ occupied. Its overlap graph has 14,273,328 vertices and 19,925,242 edges. Synchronous integer relaxation stabilizes in 129 rounds. The program then reads every transition again and checks $h(u)\ge h(v)+27b-8$, where $b$ is the appended bit. The potential is nonnegative, with $h(0)=104$. Starting from a zero-padded history and summing over $n$ edges bounds the number of ones by $(8n+104)/27$. Thus the limiting density is at most $8/27$ at cutoff 19.

The lower verifier reads the word **000001011010001000010000011** from Neon's pinned record. Its eight occupied positions modulo 27 are **5, 7, 8, 10, 14, 19, 25, 26**. It checks all $27\cdot26=702$ starts and allowed positive steps through 26 by modular indexing. The repeated word first contains a progression at step 27. It therefore attains $8/27$ through cutoff 26. Increasing the cutoff can only reduce the optimum, so the two endpoint checks prove every equality in the stated interval.

## Earlier construction and exact finite maxima

In 2005 Lorenz and Stephanie Halbeisen proved that the largest three-term-progression-free subset of the cyclic group of order 27 has eight elements. Their table gives the residues $T=\{0,1,3,4,9,10,12,13\}$. Repeating $T$ every 27 sites gives a lower bound of $8/27$ for each cutoff through 26. The missing ingredient for equality on arbitrary intervals is an upper bound that also applies to sets of other periods and sets with no period. The cutoff-19 graph above supplies that bound. [Halbeisen and Halbeisen, witness table and Proposition 2.7](https://ems.press/content/serial-article-files/45272#page=6)

Let $f_{3,D}(n)$ denote the largest number of sites that can be occupied in a length-$n$ interval while avoiding triples with steps from 1 through $D$. For every integer $q\ge0$ and every $19\le D\le26$,

$$
f_{3,D}(27q+14)=8(q+1).
$$

**Proof.** Number the sites from zero. Each of the first $q$ full periods contributes eight sites of $T$. The remaining 14 sites contain every residue in $T$, since its largest residue is 13. Any forbidden triple would reduce to a nonconstant triple modulo 27. Thus the prefix contains $8(q+1)$ admissible sites. Conversely, any set legal at cutoff $D$ is legal at cutoff 19. Substituting $n=27q+14$ into the verified inequality $27f_{3,19}(n)\le8n+104$ gives $27f_{3,D}(n)\le216(q+1)$. The bounds agree. Already at $n=14$, the excess $27\cdot8-8\cdot14=104$ shows that 104 is the smallest possible additive constant at this slope for each of the eight cutoffs.

**Original proof.** This conditional deduction remains available. The new proof discharges the upper inequality by a different certificate. It does not replay the original 19,925,242 graph edges in Lean. [Lean declarations](../../lean/Cutoff19Plateau.lean)

**Priority as of 1 December 2026.** Raff's thesis and the Raff–Zeilberger table stop at cutoff 17 for triples. The authors' 2024 supplement gives periodic words through 13, skipping 12. A search of the public citation trail and of work on bounded common differences, forbidden patterns and periodic words found no earlier proof of the cutoff-19 interval upper bound. Worldwide priority remains unverified. [Raff's thesis, Figure 2.6](https://sites.math.rutgers.edu/~zeilberg/Theses/PaulRaffThesis.pdf) · [Raff–Zeilberger, table on p. 2](https://arxiv.org/pdf/0907.2831v2#page=2) · [Authors' 2024 supplement](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/szemeredi.html)

### SAT checks at lengths 14, 41 and 68

Glucose 4 found admissible sets of sizes 8, 16 and 24 at cutoff 26. A second check tested every pair of occupied endpoints for an occupied midpoint. At cutoff 19, drat-trim verified three unsatisfiability proofs excluding sizes 9, 17 and 25. These two endpoint cutoffs cover the whole plateau at each tested length by monotonicity. The saved receipt includes the actual sites, input hashes, proof hashes and checker verdicts. [Six-case receipt](prefix_thresholds.jsonl) · [SAT replay](check_thresholds.py)

With python-sat installed and drat-trim on the executable search path, run the following from the repository root. The archived receipt used python-sat 1.9.dev21. The script writes its six JSON records to standard output and keeps the proof traces in a temporary directory.

~~~text
python -B lab/neon_plateau_replay/check_thresholds.py
~~~

## Provenance and SHA-256

Neon's exact solver, separate upstream verifier and JSONL output are pinned to commit **e8e976c9fa157e8b7c5eb99f097176b361640400**. The local C++ code constructs its own graph and potential. Its original audit source digest is preserved byte for byte. The JSON row digest below includes its terminating LF. The binary word digest uses its 27 ASCII digits alone. The transcript digest uses LF line endings. [Neon solver](https://github.com/0thernes/erdos-142-atlas/blob/e8e976c9fa157e8b7c5eb99f097176b361640400/neon4-dossier/rust/beta_exact.rs) · [Neon verifier](https://github.com/0thernes/erdos-142-atlas/blob/e8e976c9fa157e8b7c5eb99f097176b361640400/neon4-dossier/rust/verify_beta_independent.rs) · [Pinned JSONL](https://github.com/0thernes/erdos-142-atlas/blob/e8e976c9fa157e8b7c5eb99f097176b361640400/neon4-dossier/lab/results/beta_exact_rust.jsonl)

| Input or output | SHA-256 |
|---|---|
| Neon's original Rust solver | 54162acb829b925dcd74fca95655604336d054b53a9196aedb830a949d46bcb6 |
| Neon's independent Rust verifier | c68ab8672d06558ad23ec6896c53b74034d5239bf7c1fe7719db781eb2e8f003 |
| Complete pinned JSONL | 8858a6ceb2434e0c3772366574fc93035e563c467fc1ffda0cf78db4e609a83c |
| Selected JSONL record for $(k,D)=(3,19)$ | 8f473b08f92fe66f479403765e5c9934eacc1066fde397c3ca2b1fcec3ff7ba4 |
| Period-27 word | 831093c53e8f08569cc8a4636efa81ee78f19c00fbb9cd01b9a3e7008a3cc6ae |
| Local audit.cpp | 171047e5969ed210fa53340ad655d4498ba46df66031f6805ed8977e0116a844 |
| Local replay.py | 6d45438ecf1ba350f1a7e7b371496091272a380a7a0effeebeb0b1ecdce466c4 |
| Local transcript.txt | 11ed5c39bd70af8777fa23e0c6ac47d95ee3ae41cb80e642346822ad0fb086d0 |
