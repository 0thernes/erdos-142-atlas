"""Classify the periodic cutoff-27 optimizers by trimming a finite directed graph."""

from collections import deque

HISTORY = 54
MASK = (1 << HISTORY) - 1


def successors(state):
    word, excess = state
    if excess >= 2:
        yield (word << 1 & MASK, excess - 2)
    # The bit at offset zero is the most recently read site.
    if all(not ((word >> (d - 1)) & (word >> (2*d - 1)) & 1) for d in range(1, 28)):
        yield ((word << 1 | 1) & MASK, excess + 5)


def check():
    starts = {(0, 0)}
    for _ in range(HISTORY):
        starts = {v for u in starts for v in successors(u)}
    graph = {}
    seen = set(starts)
    queue = deque(starts)
    while queue:
        u = queue.popleft()
        graph[u] = set(successors(u))
        for v in graph[u]:
            if v[1] > 30:
                raise ValueError("excess violates independently established all-word bound")
            if v not in seen:
                seen.add(v)
                queue.append(v)
    vertices, edges = len(graph), sum(map(len, graph.values()))
    # Removing vertices of in-degree or out-degree zero removes no directed cycle.
    while True:
        incoming = {v for destinations in graph.values() for v in destinations}
        dead = {u for u, destinations in graph.items() if not destinations or u not in incoming}
        if not dead:
            break
        graph = {u:destinations - dead for u, destinations in graph.items() if u not in dead}
    if any(len(destinations) != 1 for destinations in graph.values()):
        raise ValueError("trimmed graph has branching")
    predecessors = [v for dest in graph.values() for v in dest]
    if len(set(predecessors)) != len(graph):
        raise ValueError("trimmed graph is not a disjoint union of cycles")

    words = []
    remaining = set(graph)
    while remaining:
        start = u = min(remaining)
        bits = []
        while u in remaining:
            remaining.remove(u)
            u, = graph[u]
            bits.append(str(u[0] & 1))
        if u != start:
            raise ValueError("walk did not close at its starting state")
        word = "".join(bits)
        word = min(word[i:] + word[:i] for i in range(len(word)))
        if any((word+word)[i:i+len(word)] == word for i in range(1, len(word))):
            raise ValueError("cycle word has a smaller period")
        if any(all(word[(i+j*d) % len(word)] == "1" for j in range(3))
               for i in range(len(word)) for d in range(1, 28)):
            raise ValueError("invalid wrapped triple in classified word")
        words.append(word)
    words.sort()
    if (len(starts), vertices, edges, len(graph), words) != (527, 2218, 1693, 56, [
            "0000000000000011011000011011", "0000010001100010000010100101"]):
        raise ValueError("orbit classification disagrees")
    a, b = ({i for i, c in enumerate(w) if c == "1"} for w in words)
    if {23*x % 28 for x in a} != b or any(w.count("1") != 8 for w in words):
        raise ValueError("mass or affine equivalence disagrees")
    print(f"Weak-prefix seeds {len(starts)}; reachable {vertices} vertices, {edges} edges.")
    print(f"After trimming: {len(graph)} vertices in two simple cycles.")
    for w in words:
        print(w)
    print("Both words have least period 28, density 2/7; multiplication by 23 relates them.")


if __name__ == "__main__":
    check()
