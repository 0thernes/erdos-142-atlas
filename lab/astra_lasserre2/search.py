"""Search for an order-two Gram certificate with NumPy, SciPy and SCS."""

import argparse
from itertools import combinations
import json
from math import sqrt
from pathlib import Path

import numpy as np
from scipy.sparse import csc_matrix
import scs


def solve(n, output, tolerance):
    rows = [sum(1 << x for x in sites) for size in range(3) for sites in combinations(range(n), size)]
    edges = [
        (1 << start) | (1 << (start + step)) | (1 << (start + 2*step))
        for step in range(1, (n - 1)//2 + 1) for start in range(n - 2*step)
    ]
    dim = len(rows)
    shape = dim*(dim+1)//2
    rhs = np.zeros(shape)
    indices, variables, values = [], [], []
    masks = {}
    row_index = 0
    for col, left in enumerate(rows):
        for i in range(col, dim):
            union = left | rows[i]
            if not union:
                rhs[row_index] = 1
            elif not any(union & edge == edge for edge in edges):
                var = masks.setdefault(union, len(masks))
                indices.append(row_index)
                variables.append(var)
                values.append(-1.0 if i == col else -sqrt(2))
            row_index += 1
    matrix = csc_matrix((values, (indices, variables)), shape=(shape, len(masks)))
    objective = np.zeros(len(masks))
    for i in range(n):
        objective[masks[1 << i]] = -1
    result = scs.solve(
        {"A": matrix, "b": rhs, "c": objective}, {"s": [dim]},
        eps_abs=tolerance, eps_rel=tolerance, max_iters=12000, verbose=False,
    )
    info = result["info"]
    print(f"N={n} dimension={dim} moments={len(masks)+1} {info['status']} "
          f"primal={-info['pobj']:.10f} dual={-info['dobj']:.10f} iterations={info['iter']}",
          flush=True)
    if output is None:
        return
    flat = result["y"]
    gram = np.zeros((dim, dim))
    offset = 0
    for col in range(dim):
        length = dim - col
        gram[col, col] = flat[offset]
        gram[col+1:, col] = flat[offset+1:offset+length]/sqrt(2)
        gram[col, col+1:] = gram[col+1:, col]
        offset += length
    eigenvalues, eigenvectors = np.linalg.eigh(gram)
    positive = eigenvalues > 1e-10
    scale = 10**8
    factors = np.rint(eigenvectors[:, positive] * np.sqrt(eigenvalues[positive]) * scale)
    output.write_text(json.dumps({"n": n, "scale": scale, "factors": factors.astype(int).tolist()},
                                 separators=(",", ":")) + "\n", encoding="ascii")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--tolerance", type=float, default=2e-5)
    args = parser.parse_args()
    solve(args.n, args.output, args.tolerance)
