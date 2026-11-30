"""Rebuild the D=19 tight core and certify the strict D=27 upper bound."""

import argparse
from fractions import Fraction
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def build_core():
    with tempfile.TemporaryDirectory() as temporary:
        binary = Path(temporary) / ("tight_core.exe" if os.name == "nt" else "tight_core")
        flags = ["-static"] if os.name == "nt" else []
        subprocess.run(["g++", "-std=c++17", "-O3", *flags, str(HERE / "tight_core.cpp"),
                        "-o", str(binary)], check=True)
        process = subprocess.run([str(binary)], check=True, stdout=subprocess.PIPE)
    lines = iter(process.stdout.decode("ascii").splitlines())
    label, *fields = next(lines).split()
    require(label == "summary", "missing compiled summary")
    names = ("vertices", "edges", "potential_rounds", "maximum_potential", "tight_edges",
             "incoming_peel_layers", "incoming_core_vertices")
    require(len(fields) == len(names), "incomplete summary")
    summary = dict(zip(names, map(int, fields)))
    graph = {}
    for line in lines:
        state, zero, one = map(int, line.split())
        require(state not in graph, "duplicate vertex")
        graph[state] = [(bit, dest) for bit, dest in enumerate((zero, one)) if dest >= 0]
    require(len(graph) == summary["incoming_core_vertices"], "incomplete incoming core")
    require(all(dest in graph for edges in graph.values() for _, dest in edges),
            "missing target in incoming core")
    return summary, graph


def components(graph):
    # Iterative Kosaraju searches avoid a dependency on graph libraries.
    reverse = {v: [] for v in graph}
    for u, edges in graph.items():
        for _, v in edges:
            reverse[v].append(u)
    ordered = []
    seen = set()
    for root in graph:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            u, edges = stack[-1]
            pair = next(edges, None)
            if pair is None:
                ordered.append(u)
                stack.pop()
            else:
                _, v = pair
                if v not in seen:
                    seen.add(v)
                    stack.append((v, iter(graph[v])))
    seen.clear()
    result = []
    for root in reversed(ordered):
        if root in seen:
            continue
        part = {root}
        seen.add(root)
        stack = [root]
        while stack:
            u = stack.pop()
            for v in reverse[u]:
                if v not in seen:
                    part.add(v)
                    seen.add(v)
                    stack.append(v)
        result.append(part)
    return result


def necklace(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def maximizing_words(graph):
    words = []
    for part in components(graph):
        start = min(part)
        if len(part) == 1 and all(v != start for _, v in graph[start]):
            continue
        require(len(part) == 27, "unexpected size of cyclic component")
        labels = []
        visited = set()
        current = start
        while current not in visited:
            visited.add(current)
            internal = [(bit, v) for bit, v in graph[current] if v in part]
            require(len(internal) == 1, "a cyclic component branches")
            bit, current = internal[0]
            labels.append(str(bit))
        word = "".join(labels)
        require(current == start and visited == part and word.count("1") == 8,
                "cyclic component is not the stated maximum-weight orbit")
        for step in range(1, 27):
            require(all(any(word[(n + j * step) % 27] == "0" for j in range(3))
                        for n in range(27)), "a word fails on the plateau")
        words.append(necklace(word))
    require(len(words) == len(set(words)), "duplicate necklace")
    return sorted(words)


def ternary_words():
    # Pick the two surviving classes mod 3, then recurse in each class.
    previous = [(0,)]
    for _ in range(3):
        new = []
        for omitted in range(3):
            first, second = [i for i in range(3) if i != omitted]
            for left in previous:
                for right in previous:
                    new.append(tuple(first + 3 * i for i in left)
                               + tuple(second + 3 * i for i in right))
        previous = new
    words = {"".join("1" if i in selected else "0" for i in range(27))
             for selected in previous}
    require(len(words) == 3**7 and gcd(27, 8) == 1, "unexpected ternary family")
    return sorted({necklace(word) for word in words})


def first_impossible_length(graph, steps):
    # At entry the earlier emitted history is zeroed: real paths form a subset.
    width = 2 * max(steps)
    keep = (1 << width) - 1
    masks = [(1 << (d - 1)) | (1 << (2 * d - 1)) for d in steps]
    active = {(u, 0) for u in graph}
    peak = len(active)
    for length in range(1, 1001):
        after = set()
        for u, history in active:
            for bit, v in graph[u]:
                if bit and any(history & mask == mask for mask in masks):
                    continue
                after.add((v, ((history << 1) | bit) & keep))
        if not after:
            return length, peak
        peak = max(peak, len(after))
        active = after
    raise ValueError("search did not establish a finite maximum")


def audit():
    result, graph = build_core()
    words = maximizing_words(graph)
    require(words == ternary_words() and len(words) == 81, "ternary classification failed")
    result.update(cyclic_components=len(words), vertices_in_cyclic_components=27 * len(words),
                  ternary_translates=27 * len(words), maximizing_necklaces=words)
    bounds = []
    for steps in [(27,), tuple(range(20, 28))]:
        impossible, peak = first_impossible_length(graph, steps)
        block = result["incoming_peel_layers"] + impossible
        delta = Fraction(1, 27 * block)
        bounds.append({"additional_steps": list(steps), "first_impossible_core_length": impossible,
                       "peak_core_history_count": peak, "slack_block_length": block,
                       "certified_gap": str(delta), "upper_density": str(Fraction(8, 27) - delta)})
    result["bounds"] = bounds
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare against the saved full result")
    args = parser.parse_args()
    result = audit()
    if args.check:
        saved = json.loads((HERE / "result.json").read_text(encoding="utf-8"))
        require(result == saved, "new computation differs from saved result")
        print("Verified", result["cyclic_components"], "maximizing necklaces")
        for bound in result["bounds"]:
            print(bound)
    else:
        print(json.dumps(result, indent=2))
