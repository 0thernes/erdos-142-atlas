"""Time a full bounded-difference graph solve and fingerprint its exact outputs."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
from time import perf_counter

import numpy as np


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("cutoff", type=int)
    parser.add_argument("--solver", type=Path, default=Path(__file__).with_name("mcode_alpha.py"))
    args = parser.parse_args()
    if args.k < 2 or args.cutoff < 1:
        parser.error("k must be at least two and cutoff must be positive")
    spec = importlib.util.spec_from_file_location("measured_solver", args.solver)
    solver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(solver)

    seconds = {}
    def timed(name, fn, *inputs):
        start = perf_counter()
        output = fn(*inputs)
        seconds[name] = perf_counter() - start
        return output

    steps = tuple(range(1, args.cutoff + 1))
    graph = timed("graph", solver.build_graph, args.k, steps)
    ratio = timed("mean", solver.max_cycle_mean, *graph)
    heights = timed("potential", solver.potential, *graph, ratio)
    if not timed("check", solver.certificate_holds, *graph, heights, ratio):
        raise ValueError("invalid upper certificate")
    word = timed("word", solver.tight_cycle_word, *graph, heights, ratio)
    if (not solver.word_avoids(word, args.k, steps) or not solver.long_segment_avoids(word, args.k, steps)
            or ratio * len(word) != word.count("1")):
        raise ValueError("invalid lower witness")

    digest = hashlib.sha256()
    for values in (*graph, heights):
        digest.update(np.asarray(values, dtype="<i8"))
    digest.update(str(ratio).encode("ascii"))
    digest.update(word.encode("ascii"))
    # On Windows psutil exposes the lifetime peak working set. The timing
    # and fingerprint also work on machines without this optional probe.
    try:
        import psutil
        peak = getattr(psutil.Process().memory_info(), "peak_wset", None)
    except ImportError:
        peak = None
    print(json.dumps({"solver_sha256": hashlib.sha256(args.solver.read_bytes()).hexdigest(),
                      "k": args.k, "steps": steps, "states": len(graph[0]), "ratio": str(ratio),
                      "word": word, "seconds": seconds, "total": sum(seconds.values()),
                      "peak_working_set_bytes": peak, "output_sha256": digest.hexdigest()}))


if __name__ == "__main__":
    main()
