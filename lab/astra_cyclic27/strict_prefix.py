"""Enumerate all positive-prefix words through the first empty level at cutoff 27."""

from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
CUTOFF = 27
END = 63
LOWER = {0, 1, 3, 4, 9, 10, 12, 13}


def certificate():
    for i in range(28):
        for d in range(1, CUTOFF + 1):
            if all((i+j*d) % 28 in LOWER for j in range(3)):
                raise ValueError("invalid period-28 lower witness")

    # A word is stored as its literal bits together with its excess.
    level = [("", 0)]
    counts = [1]
    maximum = 0
    maximizing_word = ""
    last_nonempty = []
    for n in range(1, END + 1):
        following = []
        for word, excess in level:
            if excess - 2 > 0:
                following.append((word + "0", excess - 2))
            # The rightmost vertex has index n-1, so only new triples ending there matter.
            steps = range(1, min(CUTOFF, (n-1)//2) + 1)
            if all(word[-d] == "0" or word[-2*d] == "0" for d in steps):
                following.append((word + "1", excess + 5))
        counts.append(len(following))
        for word, excess in following:
            if excess > maximum:
                maximum, maximizing_word = excess, word
        if following:
            last_nonempty = [word for word, _ in following]
        level = following
    if level:
        raise ValueError("positive-prefix language survives at tested length")
    return {"cutoff": CUTOFF, "period": 28, "occupied": sorted(LOWER),
            "score": "7*ones-2*length", "level_counts": counts,
            "total_words_including_empty": sum(counts), "maximum_score": maximum,
            "maximizing_word": maximizing_word, "last_nonempty_level": last_nonempty}


if __name__ == "__main__":
    result = certificate()
    expected = json.loads((HERE / "strict_prefix.json").read_bytes())
    if result != expected:
        raise ValueError("certificate disagrees with reconstructed language")
    normalized = (json.dumps(result, indent=2) + "\n").encode("ascii")
    print(f"Strict-prefix level 62: {result['level_counts'][62]}; level 63: {result['level_counts'][63]}")
    print(f"{result['total_words_including_empty']} words including empty; maximum score {result['maximum_score']}")
    print(f"Period-28 witness: 8 ones, all 756 cyclic triples excluded")
    print(f"LF result SHA-256 {sha256(normalized).hexdigest()}")
