# Three second moves suffice and two fail on 31 cells

**Computer-assisted result, 11 December 2026.** Fix Breaker's opening at 16 in the unbiased five-term arithmetic progression game on `[1,31]`. Before Maker plays, Breaker must specify a set of cells from which to take **only the second Breaker move**. The actual choice may depend on Maker's first move. All later moves are unrestricted. The minimum cardinality of a set preserving a Breaker win is **three**.

This is a refinement of the existing threshold computation. It concerns a fixed center opening. It makes no assertion about the optimum when Breaker may choose a different opening. The word *menu* in [Menu.lean](Menu.lean) denotes this set of second moves. All coordinates here are **one-based**.

### Sufficiency

Choose **{13, 15, 17}**. Write `x` for Maker's first cell. Each row gives one legal winning response.

| Maker's first cell | Breaker's second cell |
| --- | --- |
| 1–6, 8–13 | 15 |
| 7, 25 | 13 |
| 14–15 | 17 |
| 17–18 | 15 |
| 19–24, 26–31 | 17 |

[The lower-bound replay](replay31.txt) checks 16 continuations. The first 15 represent `x=1,…,15`. Reflection `i ↦ 32−i` covers the other half, except that blindly reflecting the response at 7 would introduce a fourth cell, 19. The extra case `(7,19)` reflects to **(25,13)** and keeps all actual choices inside the three-cell set.

### Necessity

Write `(x,y)` for the position with Maker on `x`, Breaker on `16,y`, and Maker to move. [The counterstrategies](counter31.txt) cover these 31 roots, all with Maker winning.

| Maker cell x | Breaker response y defeated by Maker | Count |
| --- | --- | ---: |
| 9 | Every legal response except 11 and 15 | 27 |
| 7 | 15, 17, 21 | 3 |
| 11 | 21 | 1 |

Suppose two choices suffice. Against **9**, one choice must belong to `{11,15}`. Against **23**, its reflection, the other must belong to `{21,17}`. These sets are disjoint. Against **7**, neither 17 nor 21 works, and 15 fails too. That forces **11**. Reflecting this argument at **25** forces **21**. Maker can now play **11**. One of the two choices is occupied, and the counterstrategy for `(11,21)` defeats the other. This rules out every set of size at most two.

In particular, 15 and 17 alone defend exactly 28 of the 30 first replies. Their only exceptions are 7 and 25. The three-cell rule repairs both with the same cell.

## Roadmap item 19 • Breaker-first five-term progressions

For the unbiased game on `[1,n]`, Breaker takes the first cell. Players then alternate claiming one free cell. Maker wins by occupying all five terms of any arithmetic progression of positive difference. Write `M_BF(5)` for the smallest board size on which Maker can force this result.

**The exact value 32 is prior Atlas work.** See [CP20F2](../v023_frontier_chain/README.md), its [strict audit](../v023_frontier_chain/receipts/mbf5_eq_32_strict_audit_receipt.txt) and [Rust source](../v023_frontier_chain/verify_v023_phase_rust.rs). Older records of 31–37, 31–36, 31–35 and 31–34 describe stages of that investigation. The search apparatus is credited to Alexander Stephen Donahue and the Atlas contributors. This follow-up supplies replay evidence and a proof of the reduction. No priority claim is made.

The neighboring extremal problem [Erdős #142](https://www.erdosproblems.com/142) asks for an asymptotic formula for the maximum size of a progression-free set. It remains open.

### How 31 and 32 suffice

All coordinates below are **one-based**. The Lean definitions and original CP20F2 receipt use zero-based indices. There are `sum(n−4d, 1 ≤ d ≤ floor((n−1)/4))` target progressions, giving 105 at 31 and 112 at 32.

* On 31, Breaker opens at 16. Reflection fixes 16 and pairs the 30 possible replies. It suffices to refute Maker's first moves 1 through 15.
* On 32, reflection pairs the 32 possible openings. Maker must win against **each** opening 1 through 16. An opening at 17 through 32 uses the reflected strategy, including every later move.
* A Maker strategy survives an interval enlargement. Play it on the original interval. If Breaker plays outside, simulate a legal inside reply on the virtual board. If Breaker later takes a previously simulated cell, simulate another free reply. Real Breaker cells inside are always contained in the virtual Breaker set. The strategy already covers every such reply. If the opening itself was outside, start by simulating an arbitrary inside opening.

[BreakerFirst.lean](BreakerFirst.lean) proves the strategy transfer, reflection and threshold implications. Its `boundary32` has two **hypotheses** about the games above. [Pairing.lean](Pairing.lean) proves the soundness of a disjoint-pairing loss criterion. The local reduction takes both game outcomes as premises. The separate transfer below supplies the upper premise. [The earlier Maker-first Lean result](../../lean/MakerBreaker5APFinal.lean) proves the win for boards of size at least 28 when Maker starts.

**What Lean proves on 32 cells.** The [guarded strategy](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/blob/4f092f4775f46024759d47463ed5469dc264adda/lean/Strict.lean) covers all openings, using 16 certificates and reflection. A continuation must admit a legal Breaker reply. [The comparison proof](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/blob/4f092f4775f46024759d47463ed5469dc264adda/lean/Comparison.lean) checks the rule against five individual points in arithmetic progression. [BoundaryTransfer.upper](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/blob/4f092f4775f46024759d47463ed5469dc264adda/lean/BoundaryTransfer.lean) proves `BreakerFirst.BF 32` using a byte-identical copy of [this game's definitions](BreakerFirst.lean). [Proof note](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/blob/4f092f4775f46024759d47463ed5469dc264adda/review/LastSquare.pdf) · [Dependency report](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/blob/4f092f4775f46024759d47463ed5469dc264adda/review/BoundaryTransfer.axioms.txt).

**What remains computational.** The transfer supplies the upper premise of `boundary32`. The theorem `BoundaryTransfer.threshold_of_lower` still assumes `∀ x, x < 15 → ¬Reply 31 15 x` in zero-based coordinates. The 31-cell search below gives computer-assisted evidence for that premise. The earlier [December 15 theorem](https://github.com/0thernes/erdos-142-mb5-minimax-lean4/tree/68f6b8f12f60b61eb32edda578ab5b7743fd6463) used an unguarded continuation that could accept a last move with no line. Its historical theorem name `MB5MinimaxCert.mb5_32_maker_wins` still denotes the weaker rule.

### Evidence and reproduction

Use this directory as the working directory. C++20, Python 3.10 or later, and Lean 4.35.0 suffice for the main replay.

```sh
g++ -O3 -std=c++20 check32.cpp -o replay
./replay moves32.txt
./replay counter31.txt --counter
python test_replay.py ./replay
g++ -O3 -std=c++20 -march=native check31.cpp -o defense
./defense --test
./defense
lean -o BreakerFirst.olean BreakerFirst.lean
LEAN_PATH=. lean Pairing.lean
LEAN_PATH=. lean Menu.lean
```

For Windows PowerShell set `$env:LEAN_PATH = "."` before the last two Lean invocations and use the corresponding `.exe` paths. On Windows with MinGW-w64, add `-static` to both compiler commands to avoid loading incompatible runtime DLLs. Run the tests in a disposable checkout to avoid creating build products in the source tree.

* **Maker strategy certificates.** [check32.cpp](check32.cpp) takes a stream of Maker moves at each fixed root. Letters A through Z encode cells 1 through 26, and a through f encode 27 through 32. A row is a depth-first traversal of Maker turns, visiting every legal Breaker response in ascending order. Only the first visit to an exact pair of occupied sets consumes a move. Repeated positions need no further data. Recursion increases the number of occupied cells, so a repeated state cannot be an active ancestor. A completed target, a live target missing just one cell, or two distinct missing pairs with a common cell terminate a branch without consuming data. In the last case Maker takes their common cell and retains two different winning threats. The checker derives these facts directly from all targets. It rejects illegal moves, exhausted input and surplus data. It has no search heuristic, symmetry pruning or potential cutoff.
* [moves32.txt](moves32.txt) has 16 rows ordered by Breaker's first cell. [Replay](replay32.txt) consumed 79,394 decisions and visited 1,640,486 replies. [counter31.txt](counter31.txt) starts with `(7,15), (7,17), (7,21), (11,21)`, followed by the 27 positions for 9 in increasing response order. [Replay](counter31-replay.txt) consumed 21,586 decisions and visited 372,774 replies. [The tests](test_replay.py) compare both receipts and reject nine damaged inputs.
* **Breaker defense.** [check31.cpp](check31.cpp) runs an independent depth-first minimax search using a 256 MiB cache keyed by the full occupied sets. A collision can only cause recomputation. It uses forced singletons, distinct threats, two-move wins and the Erdős–Selfridge potential. The search returns a failing exit status for a refutation or exhausted node budget. The 16 cases took 325,747,156 Maker-turn calls in the recorded run. An unpruned endgame check on 1,024 deterministic late positions agreed in every case (894 Maker wins and 130 losses). The recorded node counts depend on move ordering and caching.
* **Potential justification.** Each target untouched by Breaker with `r` missing cells contributes `2^(5−r)`. A completed target contributes 32. A Maker move increases the sum by precisely the incident weight at its cell. A Breaker move deletes this weight. By choosing a maximum-weight cell, Breaker removes at least the increase possible on the next Maker move, since deletion never increases another cell's weight. Thus a sum below 32 before a Breaker move excludes a win. Before a Maker move one first adds the largest possible increase. All comparisons are strict and integral.
* **Lean.** [Menu.lean](Menu.lean) proves `threeMenu`, `threeNecessary`, `failsAdjacent` and `menuBoundary`. [Axiom output](axioms.txt) accompanies the source. The finite cases are explicit hypotheses. The C++ certificates and search are external to the kernel.

### Optional search regeneration

The original CP20F2 search remains intact in the Atlas. The following commands are for the Atlas checkout. The optional generators read that sibling directory. The Dossier includes the standalone checkers, certificates, Lean sources and receipts.

```sh
python generate.py g++ > new32.txt
python generate.py g++ --counter > new31.txt
./replay new32.txt
./replay new31.txt --counter
python extract.py ../v023_frontier_chain/verify_v023_phase_rust.rs guarded.rs
rustc --edition=2021 -C opt-level=3 -C target-cpu=native guarded.rs -o guarded
./guarded
```

[generate.py](generate.py) adapts the prior depth-first proof-number search to export decisions. The search is untrusted. A generated strategy must pass the separate replay. [extract.py](extract.py) pins the source and generated Rust digests and runs the game portion with one worker. Both adaptations require the child proof numbers to support a loss and reject unexpected finite-sum saturation. The [Rust replay](rust-replay.txt) verified the **original threshold cases** in 133,482,647 nodes using the original 2²⁵-entry table. Some preliminary 2²³-entry searches exhausted their budgets. They are excluded from the evidence. Rust does not check the additional three-response result.
