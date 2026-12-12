"""Exact L3+ < L2+ replay for Z/23 and Z/29 using Python's standard library."""
import argparse
import gzip
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DUAL = HERE.parent / 'lasserre3_agl' / 'l3_exact_certs.json'


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def unique_keys(pairs):
    d = dict(pairs)
    require(len(d) == len(pairs), 'duplicate key')
    return d


def parse(raw):
    # Older, unused primal data contains decimal annotations. Keep as strings.
    return json.loads(raw, parse_float=str, parse_constant=str, object_pairs_hook=unique_keys)


def forbidden(p):
    return {sum(1 << ((a+d*i) % p) for i in range(3))
            for a in range(p) for d in range(1, (p+1)//2)}


def check_primal(p, data):
    """Check S² M = LLᵀ + R with positive, strictly dominant diagonal in R."""
    D, S = data['D'], data['S']
    require(p == data['p'], 'wrong prime')
    require(type(D) is int and type(S) is int and min(D,S) > 0, 'invalid scale')
    mu = {int(k): v for k, v in data['mu'].items()}
    require(len(mu) == len(data['mu']) and mu.get(0) == D, 'normalization')
    triples = forbidden(p)
    for mask, value in mu.items():
        require(0 <= mask < (1 << p) and bin(mask).count('1') <= 4, 'invalid mask')
        require(type(value) is int and 0 < value <= D, 'invalid moment')
        require(all(mask & t != t for t in triples), 'nonzero AP moment')
    basis = sorted(sum(1 << x for x in xs)
                   for k in range(3) for xs in combinations(range(p), k))
    L = data['L']
    require(len(L) == len(basis), 'Gram row count')
    for i, row in enumerate(L):
        require(len(row) <= i+1 and all(type(x) is int for x in row), 'Gram shape')
    margins = [S*S*mu.get(mask, 0) - sum(x*x for x in row)
               for mask, row in zip(basis, L)]
    require(min(margins) > 0, 'nonpositive diagonal')
    for i, row in enumerate(L):
        for j in range(i):
            dot = sum(x*y for x, y in zip(row, L[j]))
            off = abs(S*S*mu.get(basis[i] | basis[j], 0) - dot)
            margins[i] -= off
            margins[j] -= off
    require(min(margins) > 0, 'diagonal dominance')
    return dict(D=D, S=S, obj_num=sum(mu.get(1 << i, 0) for i in range(p)),
                rows=len(L), nonzero_moments=len(mu), minimum_dd_margin=min(margins))


def representatives(p):
    """Translation representatives of nonempty AP-free sets of size at most 3."""
    triples = forbidden(p)
    for k in (1, 2, 3):
        for tail in combinations(range(1,p), k-1):
            xs = (0,) + tail
            if sum(1 << x for x in xs) in triples:
                continue
            if all(xs <= tuple(sorted((x-a) % p for x in xs)) for a in xs):
                yield xs


def orbits(p):
    """Assign labels directly to affine images of AP-free unions."""
    labels, keys = {0: 0}, [0]

    def label(mask):
        if mask not in labels:
            xs = [x for x in range(p) if mask >> x & 1]
            mid = (p+1)//2
            if any(mask >> ((a+b)*mid % p) & 1 for a, b in combinations(xs, 2)):
                labels[mask] = -1
            else:
                index = len(keys)
                keys.append(mask)
                # All queried sets contain 0. Any image containing 0 takes
                # the form u*(X-a) for a in X and u nonzero.
                for a in xs:
                    for u in range(1,p):
                        image = sum(1 << ((x-a)*u % p) for x in xs)
                        labels[image] = index
        return labels[mask]

    shifts = [[sum(1 << ((x+t) % p) for x in xs) for t in range(p)]
              for xs in representatives(p)]
    linear = [label(v[0]) for v in shifts]
    table = [[tuple(label(u[0] | mask) for mask in v) for v in shifts] for u in shifts]
    require(keys[1] == 1, 'singleton index')
    return linear, table, len(keys)


def vector(v, n):
    require(len(v) == n and all(type(x) is int for x in v), 'invalid square vector')
    return v


def expand(p, cert):
    """Sum ordered Gram entries and all relative shifts on affine orbits."""
    linear, table, count = orbits(p)
    m = len(linear)
    require((p,m,count) == (cert['p'],cert['m'],cert['n_orbs']), 'orbit metadata')
    c, s = (vector(cert[key], p) for key in ('cos_int','sin_int'))
    # These are arbitrary integer vectors. No trigonometric identity is assumed.
    corr = [[sum(u[x]*v[(x+t) % p] for x in range(p)) for u in (c,s) for v in (c,s)]
            for t in range(p)]
    constant, varying = [0]*count, [0]*count
    b0, b1 = [], []
    for term in cert['terms']:
        w = term['w']
        require(type(w) is int and w > 0, 'nonpositive square weight')
        if term['kind'] == 'B0':
            v = vector(term['v'], m+1)
            constant[0] += w*v[0]**2
            for y, x in zip(linear, v[1:]):
                constant[y] += 2*p*w*v[0]*x
            b0.append((w,v[1:]))
        else:
            require(term['kind'] == 'B1', 'unknown square')
            b1.append((w,vector(term['a'],m),vector(term['b'],m)))
    for i in range(m):
        for j in range(m):
            fixed = p*sum(w*v[i]*v[j] for w,v in b0)
            aa = sum(w*a[i]*a[j] for w,a,b in b1)
            ab = sum(w*a[i]*b[j] for w,a,b in b1)
            ba = sum(w*b[i]*a[j] for w,a,b in b1)
            bb = sum(w*b[i]*b[j] for w,a,b in b1)
            for y,(cc,cs,sc,ss) in zip(table[i][j],corr):
                if y >= 0:
                    constant[y] += fixed
                    varying[y] += aa*cc + ab*cs + ba*sc + bb*ss
    return [a+b for a,b in zip(constant,varying)], varying


def upper(p, coefficients):
    """For moments in [0,D] get B*sum(singletons) <= p*A*D."""
    B = -coefficients[1]
    require(B > 0, 'no negative singleton coefficient')
    slack = sum(max(0,x) for x in coefficients[2:])
    A = coefficients[0] + slack
    return dict(A_exact=A, B_exact=B, pos_slack=slack, tot0=coefficients[0],
                upper_num=p*A, upper_den=B)


def expect_failure(operation, reason):
    try:
        operation()
    except ValueError as err:
        if str(err) == reason:
            return
        raise
    raise ValueError('negative control accepted: ' + reason)


def run(dual_path):
    dual_raw = dual_path.read_bytes().replace(b'\r\n', b'\n')
    duals = parse(dual_raw)['l3_int_sos_duals']
    results = {}
    hashes = {'l3_exact_certs.json (LF)': sha256(dual_raw).hexdigest()}
    for p in (23,29):
        path = HERE / f'primal{p}.json.gz'
        raw = path.read_bytes()
        hashes[path.name] = sha256(raw).hexdigest()
        data = parse(gzip.decompress(raw))
        primal = check_primal(p,data)
        cert = duals[str(p)]
        full, dropped = expand(p,cert)
        dual = upper(p,full)
        for key in ('A_exact','B_exact','pos_slack','tot0'):
            require(dual[key] == cert[key], f'dual mismatch: {key}')
        gap = primal['obj_num']*dual['upper_den'] - dual['upper_num']*primal['D']
        require(gap > 0, 'failed strict separation')

        # Exercise mathematical checks independently of the hashes.
        bad = dict(data, L=[[data['S']*data['D']]] + data['L'][1:])
        expect_failure(lambda: check_primal(p,bad), 'nonpositive diagonal')
        bad = dict(data, mu={**data['mu'], '7': 1})
        expect_failure(lambda: check_primal(p,bad), 'nonzero AP moment')
        expect_failure(lambda: upper(p,dropped), 'no negative singleton coefficient')
        results[str(p)] = dict(primal=primal, dual=dual, squares=len(cert['terms']),
                               orbits=len(full), strict_gap_cross_product=gap,
                               rejected=['oversize Gram entry','AP moment','omit all B0'])
    canonical = json.dumps(results, sort_keys=True, separators=(',',':')).encode()
    return dict(input_sha256=hashes, results=results,
                results_sha256=sha256(canonical).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--dual', type=Path, default=DUAL)
    parser.add_argument('--record', action='store_true', help='print a new receipt to stdout')
    args = parser.parse_args()
    replay = run(args.dual)
    if args.record:
        print(json.dumps(replay, indent=2, sort_keys=True))
        return
    require(replay == parse((HERE / 'receipt.json').read_bytes()), 'receipt mismatch')
    for p,result in replay['results'].items():
        lo, hi = result['primal'], result['dual']
        print(f"p={p}   L3+ <= {hi['upper_num']}/{hi['upper_den']} "
              f"< {lo['obj_num']}/{lo['D']} <= L2+   DD margin {lo['minimum_dd_margin']}")
    print('Both strict separations certified. Six negative controls rejected.')
    print('Results SHA-256', replay['results_sha256'])


if __name__ == '__main__':
    main()
