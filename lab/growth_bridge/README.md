# A common extremal function for the interval papers

[Verification note](GrowthBridge.pdf) | [LaTeX](GrowthBridge.tex) | [Lean](GrowthBridge.lean) | [Replay log](checks.txt)

[Lean proof](GrowthBridge.lean) · [Isolated replay](replay.py) · [Expected output](checks.txt) · [Interval comparisons](../SP34.md)

The three studies define the extremal number separately. A formal proof that their numbers agree allows the published inequalities to be used together, with a single definition of the maximum.

* [UniformDoubling](../uniform_doubling/Doubling.lean) counts a Boolean vector on the prefix of length $n$. Its progression test ignores all sites beyond that prefix.
* [RationalGrowth](../five_thirds/Envelope.lean) and [IntervalGrowth](../interval_growth/IntervalGrowth.lean) use predicates on the natural numbers. A maximizing predicate has support inside the interval. Their counting recursions agree by induction.

For $k\ge3$, truncate a Boolean maximizer to a predicate on the interval. Conversely take the characteristic function of a predicate maximizer. The two representations count the same points throughout the prefix. Applying the upper bound for the target representation in both directions proves equality of the extrema. The hypotheses exclude the different conventions for one-term progressions.

`GrowthBridge.comparisons` collects nine integer inequalities on `UniformDoubling.r`. It also holds at $n=0$. To form a ratio one needs $n>0$ and the positivity result in the [Boolean proof](../uniform_doubling/Doubling.lean). The formalization checks compatibility of these results and does not give a new asymptotic estimate.

## Reproduction

From the repository root with Python 3.10 or later and elan, run

~~~sh
python -B lab/growth_bridge/replay.py
~~~

The replay compiles fresh copies of the three unmodified source modules and this bridge with Lean 4.35.0 and warnings treated as errors. It checks all four bridge dependency reports, then calls `leanchecker GrowthBridge`. The checker uses the same Lean kernel implementation. The two companions' separate integer calculations can be replayed with `python -B scripts/check_sp34.py`.
