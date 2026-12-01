"""Compare MCode's contracted rotation Gram observable with one fixed matrix element."""
import argparse
from contextlib import nullcontext
import ctypes
import hashlib
import math
import os
from pathlib import Path


def replay(library_path, runtime_dir):
    runtime = os.add_dll_directory(str(runtime_dir)) if runtime_dir else nullcontext()
    with runtime:
        lib = ctypes.CDLL(str(library_path))
        double_ptr = ctypes.POINTER(ctypes.c_double)
        rotation = lib.irrep_wigner_d_matrix_batch
        rotation.argtypes = [ctypes.c_int, ctypes.c_size_t, double_ptr, double_ptr]
        rotation.restype = None
        cg = lib.irrep_cg_2j
        cg.argtypes = [ctypes.c_int] * 6
        cg.restype = ctypes.c_double

        print("Library SHA-256", hashlib.sha256(library_path.read_bytes()).hexdigest())
        coefficients = [cg(1, a, 1, b, 2, a + b) for a, b in [(1, 1), (1, -1), (-1, 1), (-1, -1)]]
        expected = [1, math.sqrt(0.5), math.sqrt(0.5), 1]
        if max(abs(v - w) for v, w in zip(coefficients, expected)) > 1e-12:
            raise ValueError(f"Spin-1 triplet mismatch: {coefficients}")
        print("Triplet coefficients (++,+-,-+,--)", coefficients)

        n = 4000
        dx = math.pi / (n - 1)
        angles = (ctypes.c_double * n)(*(i * dx for i in range(n)))
        weights = [dx * math.sin(x) for x in angles]
        mass = math.fsum(weights)
        for spin in (1, 2, 3):
            d = 2 * spin + 1
            blocks = (ctypes.c_double * (n * d * d))()
            rotation(spin, n, angles, blocks)
            gram = [[0.0] * d for _ in range(d)]
            fixed = 0.0
            for i, w in enumerate(weights):
                offset = i * d * d
                fixed += w * blocks[offset + spin * d + spin] ** 2
                for r in range(d):
                    row = blocks[offset + r * d : offset + (r + 1) * d]
                    for a in range(d):
                        for b in range(a + 1):
                            gram[a][b] += w * row[a] * row[b]
            error = max(abs(gram[a][b] - (mass if a == b else 0))
                        for a in range(d) for b in range(a + 1))
            if error > 1e-12 or abs(fixed - 2 / d) > 2e-7 or abs(mass - 2) > 2e-7:
                raise ValueError(f"Gram comparison failed at spin {spin}")
            print(f"j={spin} summed diagonal={gram[0][0]:.12f}, "
                  f"fixed m=m'=0 integral={fixed:.12f}, contracted error={error:.3g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("library", type=Path, help="Path to a built libirrep shared library")
    parser.add_argument("--runtime-dir", type=Path, help="Optional Windows MinGW DLL directory")
    args = parser.parse_args()
    replay(args.library.resolve(), args.runtime_dir.resolve() if args.runtime_dir else None)
