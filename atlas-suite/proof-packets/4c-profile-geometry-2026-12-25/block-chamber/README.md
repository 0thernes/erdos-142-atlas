# 4c Carry-block chamber (private finite research witness)

Open 4c-Carry-Block-Chamber.html locally. No network, frameworks, remote assets or publication. The browser does exact BigInt arithmetic on all integer words, digits, scores, carry transitions and histogram counts.

Base 15, six digits, block radix 15^6 = 11,390,625. A=(5171,1719251,3433331) and B=(5171,2668429,5331687) are nontrivial integer APs; their square-digit scores are (367,367,355) and (367,355,355). Reversed endpoint blocks Aʳ and Bʳ also satisfy the AP identity; each block has zero terminal carry. Concatenate A,Aʳ,B,Bʳ in order of increasing significance. The three words are a proper AP and EACH has histogram {355:2,367:2} and score 1444. Their underlying digit histograms are not all equal.

The A+B preset exactly demonstrates that zero second difference of scores alone does not imply equal scores. It has scores 734,722,710. Rotation and endpoint reversal preserve the four-block witness. This is a finite obstruction for additive functions of these block scores or filters based only on their histogram. It is not a global 4c lower bound, an improved construction, an independent priority claim, or a proof of impossibility for nonseparable carry-aware methods.

## Reproduction
- py -3.12 verify.py: independent exact integer replay of all 24 block permutations × 2 endpoint choices = 48 cases plus three negative controls. Receipt stores actual digit histograms and six-step signed carries.
- node qa-model.cjs: 12 checks, including literal large integers, exact signed score defects, reversal, rotation, negative carry mutation.
- PowerShell qa-browser.ps1: 14 actual Edge DOM checks each at measured 1440 and 320 CSS pixels, both passed. Isolated headless profile; these are interaction/layout checks, not screen-reader or pixel-level visual certification.

No Lean proof included or claimed here. The A/B witness values originated in the research working session; this packet independently checks them and illustrates the finite construction.
