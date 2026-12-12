"""Exhaustive finite verification of the prefix and buffer bounds."""
from collections import Counter, defaultdict
from itertools import combinations, product
import json


def require(ok, evidence):
    if not ok:
        raise ValueError(evidence)


def intervals(bound=16, max_k=9):
    counts = Counter()
    best, size = {}, {}
    for k in range(3, max_k+1):
        edges = [sum(1 << (a+i*d) for i in range(k))
                 for d in range(1,(bound-1)//(k-1)+1)
                 for a in range(bound-(k-1)*d)]
        for n in range(bound+1):
            best[k,n], size[k,n] = [], -1
        for mask in range(1 << bound):
            counts['masks'] += 1
            if any(mask & e == e for e in edges):
                continue
            count = bin(mask).count('1')
            for n in range(mask.bit_length(),bound+1):
                if count > size[k,n]:
                    size[k,n], best[k,n] = count, []
                if count == size[k,n]:
                    best[k,n].append(mask)
        require(all(best[k,n] for n in range(bound+1)),k)
    for k,j in combinations(range(3,max_k+1),2):
        s = j-k
        for t in range(bound+1):
            limit = (s*t+s)//(s+1)
            for L in range(bound+1):
                h = L+max(0,L-1)//s
                require((h <= t) == (L <= limit),(s,t,L))
                counts['cut_equivalences'] += 1
                if L > t or h > bound:
                    continue
                cost = size[j,L]-size[k,h]
                require(size[j,t]-size[k,t] >= cost,(j,k,t,L,cost))
                counts['persistent'] += 1
                counts['positive_costs'] += int(cost > 0)
                if h <= t:
                    require(size[j,t] >= size[j,L]+size[k,t-h],(s,j,L,t))
                    counts['splices'] += 1
            for n in range(t,bound+1):
                gap = size[j,n]-size[k,n]
                for mask in best[k,n]:
                    low = bin(mask & ((1 << t)-1)).count('1')
                    require(low+gap >= size[j,limit],(k,j,n,t,mask))
                    counts['optimal_prefixes'] += 1
                    counts['tight_prefixes'] += int(low+gap == size[j,limit] and limit > 0)
        for L in range(1,1+bound//(2**s)):
            rhs = size[j,L]-size[k,2**s*L]
            witnesses = [i for i in range(k,j)
                         if all(s*(size[i+1,n]-size[i,n]) >= rhs
                                for n in range(2**(j-1-i)*L,bound+1))]
            require(witnesses,(k,j,L))
            counts['telescopes'] += 1
            counts['positive_telescopes'] += int(rhs > 0)
        for L in range(1,bound+1):
            for b in range((L-1)//s):
                d = b+1
                progression = [L-1-s*d+i*d for i in range(j)]
                require(min(progression) >= 0 and progression[s] == L-1
                        and progression[s+1] == L+b and j-(s+1) < k,(k,j,L,b))
                counts['short_buffer_failures'] += 1
    return {'counts':dict(counts),'maxima':{str(k):[size[k,t] for t in range(bound+1)]
                                             for k in range(3,max_k+1)}}


def boxes():
    records = []
    for m,M in [(2,4),(3,4),(4,3)]:
        Q,B = m*M*M,4*M
        E = (0,1)
        for v in product(E,repeat=5):
            w = list(v)
            for _ in range(3):
                w = [y-x for x,y in zip(w,w[1:])]
            require(any(w) or len(set(v)) == 1,v)
        bins = defaultdict(list)
        for v in product(range(M),repeat=m):
            for e in E:
                b = sum(x*x for x in v)+Q-e
                bins[b].append(sum(x*B**i for i,x in enumerate(v)))
        b = max(bins,key=lambda a:(len(bins[a]),-a))
        S = set(bins[b])
        require(len(S) == len(bins[b]) and max(S)<B**m and 2*Q*len(S)>=M**m*len(E),S)
        for x,y in combinations(sorted(S),2):
            require(any(x+j*(y-x) not in S for j in (2,3,4)),(x,y))
        records.append(dict(m=m,M=M,shift=b,digit_count=len(S),codes=sorted(S)))
    return records


if __name__ == '__main__':
    print(json.dumps(dict(interval=intervals(),boxes=boxes()),sort_keys=True,indent=2))
