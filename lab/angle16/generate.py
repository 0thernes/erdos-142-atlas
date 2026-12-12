"""Find and certify positive degree-four moment matrices on Z/pZ.

Search uses Newton steps on two real Fourier blocks. No Fourier calculation,
eigensolver, or numerical tolerance is used for acceptance: check() works
directly on every entry of the original matrix by exact integer arithmetic.
"""
from itertools import combinations, permutations
from pathlib import Path
import json
import gzip
import os
import sys

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import numpy as np


def orbits(p):
    """Return bitmask -> affine orbit number on 3-AP-free supports of size ≤4."""
    lookup = {}
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    masks = {}
    for d in range(5):
        for x in combinations(range(p), d):
            if any((2*a-b) % p in x for a,b in permutations(x,2)):
                continue
            canon = x if d == 0 else (0,) if d == 1 else min(
                tuple(sorted((i-a)*inv[(b-a)%p] % p for i in x))
                for a,b in permutations(x,2))
            masks[sum(1 << i for i in x)] = lookup.setdefault(canon, len(lookup))
    return masks


def fourier(p, orb):
    n = (p - 1)//2 + 2
    reps = [(), (0,)] + [(i, -i) for i in range(1, n-1)]
    A = np.zeros((2, 1+max(orb.values()), n, n))
    row = lambda i,t: sum(1 << ((k+t) % p) for k in reps[i])
    for i in range(n):
        for j in range(n):
            for t in range(p):
                y = orb.get(row(i,0)|row(j,t))
                if y is not None:
                    A[0,y,i,j] += 1/(p**(0.5*((i==0)+(j==0))))
                    if i*j:
                        A[1,y,i,j] += np.cos(2*np.pi*t/p)
    return [A[0], A[1,:,1:,1:]]


def newton(p, blocks):
    n = len(blocks[0])-1
    x = np.full(n, 1e-9)
    x[0],x[1] = 0.4/p, 0.2/(p*p)
    def barrier(x, c, derivatives=True):
        if np.min(x) <= 0:
            return None
        g = 1/x
        g[0] += p/c
        H = np.diag(1/x**2)
        val = p*x[0]/c + sum(np.log(x))
        for A in blocks:
            M = A[0] + np.einsum('i,ijk->jk', x, A[1:])
            try:
                T = np.linalg.cholesky(M)
            except np.linalg.LinAlgError:
                return None
            val += 2*sum(np.log(T.diagonal()))
            if derivatives:
                U = np.linalg.inv(T)
                V = U @ A[1:] @ U.T
                g += np.trace(V,axis1=1,axis2=2)
                Vf = V.reshape(n, -1)
                H += Vf @ Vf.T
        return val,g,H
    for c in [3.0**(-j) for j in range(14)]:
        for iteration in range(70):
            val,g,H = barrier(x,c)
            dx = np.linalg.solve(H,g)
            if dx @ g < 1e-10:
                break
            a = 1.
            while a > 1e-13:
                b = barrier(x + a*dx, c, False)
                if b and b[0] >= val + 0.05*a*(dx @ g):
                    break
                a *= 0.5
            if a <= 1e-13:
                break
            x += a*dx
        yield np.r_[1.,x]


def matrix(masks, mu):
    return np.array([[mu.get(i|j,0) for i in masks] for j in masks], dtype=np.int64)


def check(data):
    p, D, S = data['p'], data['D'], data['S']
    mu = {int(i):m for i,m in data['mu'].items()}
    assert 0 < D <= 10**9 and 0 < S and D*S*S < 2**62
    assert mu[0] == D
    forbidden = {sum(1 << ((a+j*d)%p) for j in range(3))
                 for a in range(p) for d in range(1,p)}
    for mask,m in mu.items():
        assert 0 <= m <= D and 0 <= mask < 1 << p and bin(mask).count("1") <= 4
        assert all(mask & triple != triple for triple in forbidden)
    masks = sorted([0] + [1<<i for i in range(p)] +
                   [(1<<i)|(1<<j) for i,j in combinations(range(p),2)])
    assert data['masks'] == masks
    L = data['L']
    assert len(L) == len(masks)
    for row in L:
        assert len(row) == len(masks)
        # Cauchy-Schwarz bounds absolute dot-product sums before int64 matmul.
        assert sum(x*x for x in row) <= D*S*S
    Q = np.array(L, dtype=np.int64)
    R = matrix(masks,mu)*(S*S)-Q@Q.T
    margin = min(2*int(row[i])-sum(abs(int(x)) for x in row) for i,row in enumerate(R))
    assert margin > 0 and margin == data['margin']
    obj = sum(mu[1<<i] for i in range(p))
    assert obj == data['obj_num']
    return margin


def build(p,D,orb,solution):
    values = [round(float(v)*D) for v in solution]
    mu = {k:values[i] for k,i in orb.items() if values[i]}
    masks = sorted(i for i in orb if bin(i).count("1") <= 2)
    M = matrix(masks,mu)
    eig = np.linalg.eigvalsh(M)[0]
    if eig <= 0:
        return
    T = np.linalg.cholesky(M-0.8*eig*np.eye(len(masks)))
    for S in [1000,10000,100000,300000,1000000]:
        if D*S*S >= 2**62:
            continue
        L = np.rint(S*T).astype(np.int64)
        R = M*(S*S)-L@L.T
        margin = min(2*int(row[i])-sum(abs(int(x)) for x in row) for i,row in enumerate(R))
        if margin > 0:
            return dict(p=p,D=D,masks=masks,mu=mu,S=S,scale=S*S,L=L.tolist(),
                        margin=margin, obj_num=values[1]*p,orbit_values=values)


def save_compact(result, outdir):
    data = {key: result[key] for key in ('p','D','S','mu')}
    data['L'] = []
    for i,row in enumerate(result['L']):
        if any(row[i+1:]):
            raise ValueError('expected a lower triangular Gram factor')
        data['L'].append(row[:i+1])
    raw = (json.dumps(data, separators=(',',':')) + '\n').encode('ascii')
    path = outdir / f"primal{result['p']}.json.gz"
    with path.open('wb') as dest:
        with gzip.GzipFile(filename='', mode='wb', fileobj=dest, mtime=0) as stream:
            stream.write(raw)


def main():
    if len(sys.argv) != 2:
        raise SystemExit('usage: python generate.py OUTPUT_DIRECTORY')
    outdir = Path(sys.argv[1])
    outdir.mkdir(parents=True, exist_ok=True)
    for p in (23,29):
        orb = orbits(p)
        blocks = fourier(p,orb)
        candidates = list(newton(p,blocks))
        print(p, 'objectives', [round(p*x[1],6) for x in candidates])
        for it in [8,9,10,7,6]:
            result = build(p,10**7,orb,candidates[it])
            if result:
                break
        assert result
        print(p, result["obj_num"],result["D"],result["S"],result["margin"])
        check(result)
        save_compact(result, outdir)
        print(result['orbit_values'])


if __name__ == "__main__":
    main()
