"""Upper certificates on positive-surplus prefixes, with independent periodic lower witnesses."""

import argparse
from collections import deque
import json
from pathlib import Path


# Words are chronological. Different shift/bit conventions for upper and lower checks.
CASES = (
    (28, 8, 29, 28, "11000000000000000110110000110"),
    (29, 10, 37, 36, "0100010000000001000000110011000001011"),
    (37, 10, 39, 38, "000100000001100110000001011010001000000"),
)


def next_states(history, cutoff, mask):
    shifted = (history << 1) & mask
    yield shifted, 0
    if all(not ((history >> (step - 1)) & (history >> (2*step - 1)) & 1)
           for step in range(1, cutoff + 1)):
        yield shifted | 1, 1


def upper(cutoff, p, q):
    window = (1 << (2*cutoff)) - 1
    heights = {0: 0}
    queue = deque([0])
    while queue:
        source = queue.popleft()
        for target, bit in next_states(source, cutoff, window):
            score = heights[source] + q*bit - p
            if score > 0 and score > heights.get(target, -1):
                heights[target] = score
                queue.append(target)

    # Explicitly check the inductive invariant after all updates.
    transitions = 0
    for source, height in heights.items():
        for target, bit in next_states(source, cutoff, window):
            score = height + q*bit - p
            if score > 0:
                assert target in heights and heights[target] >= score
                transitions += 1
    return len(heights), max(heights.values()), transitions


def lower(word, cutoff, p, q):
    length = len(word)
    assert set(word) <= {"0", "1"} and word.count("1")*q == p*length
    for i in range(length):
        for d in range(1, cutoff+1):
            assert any(word[(i+j*d) % length] == "0" for j in range(3))
    return [i for i, bit in enumerate(word) if bit == "1"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    rows = []
    for d,p,q,last,word in CASES:
        states, height, transitions = upper(d,p,q)
        rows.append(dict(first_cutoff=d, last_cutoff=last, numerator=p, denominator=q,
                         states=states, max_surplus=height, positive_transitions=transitions,
                         period=len(word), occupied=lower(word,last,p,q)))
    states, height, transitions = upper(39, 1, 4)
    witness39 = "1101000110100000001000000000000010000110010100000000"
    rows.append(dict(first_cutoff=39, numerator=1, denominator=4,
                     states=states, max_surplus=height, positive_transitions=transitions,
                     kind="upper bound", lower_numerator=3, lower_denominator=13,
                     lower_period=len(witness39), occupied=lower(witness39,39,3,13)))
    output = json.dumps(rows, indent=2) + "\n"
    if args.verify:
        assert output == Path(__file__).with_name("result.json").read_text(encoding="ascii")
        print("Upper invariants and periodic lower witnesses agree on all recorded cutoffs.")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
