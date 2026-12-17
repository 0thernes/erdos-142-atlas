# Attack 18 · Two finite restrictions for three-term progression-free sets

**Status — computer-assisted.** Both unrestricted existence questions remain open here. These results do not give the asymptotic formula in [Erdős problem 142](https://www.erdosproblems.com/142).

| Instance | What the enumerations exclude | Remaining search |
|---|---|---|
| 44 sites in [212] | Any 20 unordered pairs of distinct sites with a common sum, even when the other four points are unrestricted | At most 19 such pairs at each sum, hence at least six points unpaired at each sum |
| 65 sites in [365] | Retaining 51 or more of the 64 ternary seed points | Overlap at most 50, hence at least 14 deletions and 15 additions |

[Paper](Attack18.pdf) · [LaTeX source](Attack18.tex) · [Lean reduction](Attack18.lean) · [Axiom report](lean-check.txt) · [Replay checker](verify.py)

## The pair search

A common sum determines a reflection. Choose any 20 pairs of that sum. The pairs are disjoint. Reflect the interval if necessary to bring the one-based sum down to at most 213. Translate just those pairs until the sum is 212 or 213. The smaller member of every pair labels an orbit. A progression in the union of selected orbits uses two or three orbits, so we can test the union by storing forbidden pairs and triples of labels. A graph of current conflicts bounds further choices by a partition into cliques. For every valid 40-point union, the search undoes **every** possible translation, then permits any additional sites in the entire original interval. Neither endpoint is forced.

| One-based sum after translation | Free unions | Placements | Maximum size after adding arbitrary sites |
|---|---:|---:|---:|
| [212](folded-20-212.json) | 15,038 | 30,846 | 42 |
| [213](folded-20-213.json) | 34,527 | 61,101 | 42 |

The maximum is exactly **42** for sets with at least 20 pairs of some sum. Both saved witnesses consist of 21 pairs, so 42 is also sharp when 21 pairs are required, separately for each parity. The limit of 19 pairs therefore holds for 43-point sets too. The maxima include the 40 starting sites. Placements may share extensions. The two saved reports give a largest example for each parity, histograms and search counts.

## The ternary search

In zero-based coordinates let S be the numbers with five ternary digits in {0,1}, padded with leading zeros. The full seed is T = S ∪ (243 + S). For [365] add one to every coordinate. The 32 pairs about the midpoint imply that 182 is impossible with fewer than 32 deletions. After reflection at least 33 selected sites belong to 0 through 181.

Choose the surviving left seed points and enough left newcomers to make 33. Each newcomer forces deletions on the right, either directly or through a pair of right seed points that cannot both survive. The program enumerates covers of these pairs, including optional extra deletions. It checks the remaining nonseed sites on **both** sides for an extension to 65. The [depth-13 log](halves-13.txt) records 2,438,533 choices of left prefix and right deletion mask that reached this last screening. These counts are search states, not distinct 65-point sets.

Two implementations agree on the complete right-mask counts at budgets 9 and 10. The C++ search incrementally retains seed sites. The JavaScript cross-check lists left deletion masks and assigns each candidate a necessary blocking pair. Both use the same mathematical half-interval reduction. A later Rust implementation also reproduced the table at total budget 12, including its row with 11 left deletions. The separate total-budget-11 run is recorded only in C++.

## The thirteen-deletion search

At total budget 13 the [C++ log](halves-13.txt) and [Rust log](halves-13-rust-replay.txt) agree on all fourteen rows after line-ending normalization. Both reach `EXHAUSTED` without reporting a witness. They use the same mathematical reduction. They count 669,531,547 viable left masks, 10,928 prefixes meeting the forced-deletion bound, 2,438,533 right completions and 100 recursive tail calls. A prefix can represent several sets and several prefixes can come from the same set.

If exactly 14 or 15 seed points are deleted, the [common endpoint study](ternary_faces/README.md) forces at least 10 or 11 added sites, respectively, to have exactly two ones in the ternary expansion of twice the site. All these coordinates are zero-based.

## Reproduce

Run from this directory with Python 3.9+, Node.js, a C++20 compiler, Rust and the pinned Lean 4.35.0 toolchain. The supplied commands use g++ by default. Set CXX to select another compiler supporting the indicated flags.

```sh
python -B verify.py
python -B verify.py --quick
python -B verify.py --full
```

The first command validates the saved summaries, witness sets and consistency of the counts. It cannot establish exhaustion from summaries alone. The quick check compiles both native programs, compares the C++, Rust and JavaScript counts at depth eight, runs 381 folded checks and 98 extension checks, and replays Lean. The full check instead runs the main enumerations and compares their outputs, including direct C++ and Rust comparisons at budgets 12 and 13 and the JavaScript checks at 9 and 10. Allow time for hundreds of millions of recursive calls. The main computations can also be run directly.

```sh
node folded.mjs 20 212
node folded.mjs 20 213
g++ -std=c++20 -O3 -march=native halves.cpp -o halves
./halves 13
rustc -O halves_rust.rs -o halves_rust && ./halves_rust 13
```

**Rust cross-check at budget 12.** The [Rust implementation](halves_rust.rs) computes conflict masks by scanning the bits directly. The table in the [historical receipt](halves-12-rust-replay.txt), after its preamble, matches [the C++ output](halves-12.txt) at all 13 left-deletion counts. Its historical header gives a different digest from the committed LF file. The SHA-256 of the committed table is `4313814176a170c56b337bc8657e2920f4a405e7d772a4132d12390f06bcc445`. The verifier compares the table content directly.

**Which additions are possible?** The [common endpoint study](ternary_faces/README.md) proves a restriction valid at every ternary depth. In six digits it gives a separate sharp table for the additions with four free coordinates. The [paper](ternary_faces/TernaryFaces.pdf) distinguishes the structural proof and four examples checked in Lean from the two finite searches.

**Proof boundary.** Lean checks the central obstruction, half counts, distinct digit indices, reflection normalization, progression invariance and counting of paired and single sites. The ternary exclusion relies on C++ and Rust. The reflection-pair exclusion relies on JavaScript. There is no global UNSAT proof, LRAT certificate or Lean verification of the enumeration here.

## Prior work and credit

[Mehmet Ergezer’s campaign](https://arxiv.org/abs/2606.04016) and [archived data](https://zenodo.org/records/21413746) give the 43-point witness and reported 43–44 bracket. The [earlier collaborative Atlas census](https://github.com/0thernes/erdos-142-atlas/tree/b215cebcffe5a131b517e2074b07e4afdce244b9/lab/szekeres365-neighborhood) reached seven ternary deletions. The present calculations extend that local exclusion and study a separate restriction independent of any particular 43-point witness. Alexander Stephen Donahue and the collaborative Erdős 142 project used Codex agents for research, implementation and verification. No priority or peer-review claim is made.
