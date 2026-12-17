# Selected replay output · 17 December 2026

[Scope and commands](REVIEW.md) · [New computation](calc.json)

These extracts retain the checked counts. Job paths, terminal metadata and build progress are omitted.

## Cutoff 19

~~~text
Neon revision e8e976c9fa157e8b7c5eb99f097176b361640400
JSONL SHA-256 8858a6ceb2434e0c3772366574fc93035e563c467fc1ffda0cf78db4e609a83c
period 27, eight ones at zero-based residues [5, 7, 8, 10, 14, 19, 25, 26]
702 start/step tests passed; first positive progression step 27
all inequalities pass; V=14273328 E=19925242 synchronous rounds=129 maximum h=104 h[0]=104
beta_3([D]) = 8/27 for D=19 through 26 inclusive
~~~

## Tight graph at 19

~~~text
Verified 81 maximizing necklaces
{'additional_steps': [27], 'first_impossible_core_length': 69, 'peak_core_history_count': 4099, 'slack_block_length': 195, 'certified_gap': '1/5265', 'upper_density': '1559/5265'}
{'additional_steps': [20, 21, 22, 23, 24, 25, 26, 27], 'first_impossible_core_length': 68, 'peak_core_history_count': 3650, 'slack_block_length': 194, 'certified_gap': '1/5238', 'upper_density': '517/1746'}
~~~

## Positive prefixes at 27

~~~text
Strict-prefix level 62: 1; level 63: 0
79685 words including empty; maximum score 30
Period-28 witness: 8 ones, all 756 cyclic triples excluded
LF result SHA-256 8df8731bfd1db985de7616a77b99c5ca165102eaffb0be7eda3bc66b1ecaf616
~~~

## Cycles at 27

~~~text
Weak-prefix seeds 527; reachable 2218 vertices, 1693 edges.
After trimming: 56 vertices in two simple cycles.
0000000000000011011000011011
0000010001100010000010100101
Both words have least period 28, density 2/7; multiplication by 23 relates them.
~~~

## Three terms at 39

~~~text
39	3/13	12/52	UPPER	11481450	11504656	85	11503082
~~~

## Three terms at 52

~~~text
VERIFIED D=52 p=14 q=65 max=466 checkpoints=236797 checked=208813335 leaves=288414
~~~

## Four terms at 22

~~~text
VERIFIED D=1 p=3 q=4 max=3 checkpoints=1 checked=4 leaves=1
8 malformed or false certificates rejected
VERIFIED D=22 p=16 q=39 max=236 checkpoints=1130075 checked=811806470 leaves=1654840
~~~

## Four terms at 23 through 26

~~~text
Verified 702 cyclic start/step pairs, 28 prefix weights and the sharp intercept witness.
VERIFIED D=1 p=3 q=4 max=3 checkpoints=1 checked=4 leaves=1
8 malformed or false certificates rejected
VERIFIED D=23 p=11 q=27 max=166 checkpoints=154591 checked=1072566147 leaves=187904
VERIFIED D=24 p=11 q=27 max=166 checkpoints=12079 checked=783566363 leaves=14428
VERIFIED D=25 p=11 q=27 max=166 checkpoints=1986 checked=702973950 leaves=2123
VERIFIED D=26 p=11 q=27 max=166 checkpoints=291 checked=687207046 leaves=384
~~~

## One-round relaxation

~~~text
Verified 15 feasible primal vectors and 15 nonnegative exact dual sums.
3:2 4:3 5:4 6:4 7:4 8:60/13 9:36/7 10:166/29 11:44/7 12:48/7 13:52/7 14:8 15:60/7 16:64/7 17:68/7
~~~

## Forty-step walk

~~~text
Independent half-interval census and incoming walk agree on all 20 supports and 100 exact values.
~~~

## Named Mathlib job 154554634522

~~~text
2026-12-17T18:22:15.0858869Z Verified 33 Lean compilation receipts.
2026-12-17T18:22:18.5715615Z 'FV142A.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5716247Z 'FV142A.variants_lower_of_erdos3' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5716921Z 'GrokFV.exists_free_not_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5717512Z 'GrokFV.variants_lower_of_erdos3' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5718161Z 'GrokFV.three_noPowerLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5719205Z 'HistoricalFindings.maxCard_three_eq_rothNumberNat' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5720569Z 'GrokStmt.sandwich_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5721307Z 'GrokStmt.thm5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5722103Z 'GrokStmt.beta_three_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5723019Z 'GrokStmt.thm5_5' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5723882Z 'GrokStmt.cor5_9_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5724723Z 'GrokStmt.fixed_index_4096_from_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5725585Z 'GrokU.grokU_not_below_half' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5726457Z 'GrokU.tendsto_UFull_div' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5727270Z 'GrokU.thm5_13_limit_of_N26' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5727993Z 'GrokU.thm5_13_below_half_all_N' depends on axioms: [propext, Classical.choice, Quot.sound]
2026-12-17T18:22:18.5728946Z Verified 16 named dependency reports from 9 modules.
~~~

## Additional checks

The second-lift exact arithmetic replay reproduced [the saved JSON](../../../lab/sa2_exact_limit/results.json) including the three negative controls. The [length-211 coordinate checker](../../../lab/witness211/verify.py) tested 11,025 interval triples and 12,341 occupied triples, with zero violations.
