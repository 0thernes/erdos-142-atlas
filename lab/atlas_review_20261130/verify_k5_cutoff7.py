"""Check the finite-surplus certificate and the periodic word in k5-cutoff7.md."""
from collections import deque


WORD = "1110110101111011110001001"
P, Q = WORD.count("1"), len(WORD)
D = 7
HISTORY_MASK = (1 << (4 * D)) - 1
# Bit j of a history is the bit written j+1 positions before the new bit.
FORBIDDEN = [sum(1 << (t * step - 1) for t in range(1, 5)) for step in range(1, D + 1)]


def first_step(word):
    return next(step for step in range(1, len(word) + 1)
                if any(all(word[(start + t * step) % len(word)] == "1" for t in range(5))
                       for start in range(len(word))))


def transitions(history, surplus):
    for bit in (0, 1):
        score = surplus + Q * bit - P
        if score <= 0:
            continue
        if bit and any(history & forbidden == forbidden for forbidden in FORBIDDEN):
            continue
        yield ((history << 1) | bit) & HISTORY_MASK, score


def verify():
    if (P, Q, first_step(WORD), first_step("10")) != (16, 25, 25, 2):
        raise ValueError("Periodic witness or negative control failed")
    sharp = set(range(1, 20)) - {5, 10, 15}
    if (Q * len(sharp) - P * 19 != 96 or
        any(all(x + i * d in sharp for i in range(5)) for d in range(1, 5) for x in sharp)):
        raise ValueError("The finite sharpness witness failed")
    best = {0: 0}
    queue = deque([0])
    while queue:
        h = queue.popleft()
        for target, score in transitions(h, best[h]):
            if score > best.get(target, -1):
                best[target] = score
                if score > 96:
                    raise ValueError("The claimed finite surplus was exceeded")
                queue.append(target)
    peak = max(best.values())
    if (len(best), peak) != (6110, 96):
        raise ValueError(f"Unexpected certificate size or maximum: {len(best)}, {peak}")
    edges = 0
    for history, surplus in best.items():
        for target, score in transitions(history, surplus):
            if target not in best or best[target] < score:
                raise ValueError("The final history potentials fail a transition inequality")
            edges += 1
    print(f"{len(best)} histories, {edges} checked transitions, maximum surplus {peak}.")
    print("25 f_{5,7}(n) <= 16n+96. The period-25 witness gives beta_5(D)=16/25 for 7<=D<=24.")


if __name__ == "__main__":
    verify()
