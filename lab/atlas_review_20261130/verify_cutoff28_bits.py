"""Verify the cutoff-28 finite certificate by scanning whole candidate bitstrings."""
import json
from pathlib import Path

folder = Path(__file__).resolve().parent
reference = json.loads((folder / "words-28-8-29.json").read_text())
level = [0]
counts = [1]
peak = 0
for length in range(1, 70):
    candidates = []
    for prefix in level:
        for bit in (0, 1):
            word = (prefix << 1) | bit
            excess = 29 * word.bit_count() - 8 * length
            if excess <= 0:
                continue
            if any(word & (word >> d) & (word >> (2*d))
                   for d in range(1, min(28, (length-1)//2)+1)):
                continue
            candidates.append(word)
            peak = max(peak, excess)
    counts.append(len(candidates))
    level = candidates

assert counts == reference["level_counts"] and peak == 136 and not level
residues = {0, 1, 3, 4, 9, 10, 12, 13}
assert all({x, (x+d)%29, (x+2*d)%29} - residues
           for x in range(29) for d in range(1, 29))
print(f"{sum(counts)} strict prefixes including empty, {counts[-2]} at 68, {counts[-1]} at 69, peak {peak}.")
