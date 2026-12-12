# SPDX-License-Identifier: MIT OR Apache-2.0
"""Finite prime cases for the mixed van der Waerden problem.
Alexander Stephen Donahue, 2026. Python 3.10+, standard library only.

Enumerate the transversals of size p-1+t at n=p(p-1)+t for t=0,1,2.
No bounds on the number of search nodes, external
tables, time limits or probabilistic pruning are used.
"""
from functools import lru_cache
from itertools import combinations as comb, combinations_with_replacement as combwr
from math import isqrt
import sys


@lru_cache(None)
def singles(p,s):
    """Possible offsets in s consecutive singly occupied p-blocks.

    Gaps <= p give nonincreasing offsets. Each d-block subrun
    contains d hits and partitions into d progressions of step d,
    one per residue. Hence every pair closer than d blocks has
    distinct residues mod d. Two d-block windows shifted one block
    show that a pair d blocks apart has the same residue mod d.
    These necessary tests apply also to truncated runs at either end.
    """
    words=[]
    stack=[]
    def rec():
        i=len(stack)
        if i==s:
            words.append(tuple(stack))
            return
        for x in range(1,(stack[-1] if stack else p)+1):
            if all((x-y)%(i-j)==0 and
                   all(((i-j)*p+x-y)%d for d in range(i-j+1,s+1))
                   for j,y in enumerate(stack)):
                stack.append(x)
                rec()
                stack.pop()
    rec()
    return words


def check(p,t):
    if p<5 or any(p%d==0 for d in range(2,isqrt(p)+1)):
        raise ValueError("expected a prime >=5")
    n=p*(p-1)+t
    # The largest possible progression step is at most p.
    edges=sorted([range(a,a+d*p,d) for d in range(1,p+1)
                  for a in range(1,n-(p-1)*d+1)],key=lambda e:e[-1])
    cover=[0]*(n+1)
    for ei,e in enumerate(edges):
        for x in e:
            cover[x]|=1<<ei

    @lru_cache(None)
    def choices(i,s,b):
        """All local choices and the inverse index from edges to choices.

        i is a zero-based starting block. s counts blocks. A run with
        b=1 uses one hit in each block. Otherwise s=1 and all b-subsets
        are considered. Block p-1 is the final t-site tail.
        """
        if b==1 and i<p-1:
            candidates=singles(p,s)
        else:
            candidates=comb(range(1,(t if i==p-1 else p)+1),b)
        out=[]
        total=0
        sites=[0]*(s*p)
        for ind,word in enumerate(candidates):
            mask=0
            for j,x in enumerate(word):
                pos=(j if b==1 else 0)*p+x-1
                mask|=cover[i*p+pos+1]
                sites[pos]|=1<<ind
            out.append((mask,tuple(i*p+(j*p if b==1 else 0)+x for j,x in enumerate(word))))
            total|=mask
        cache={}
        def accepts(ei):
            if ei not in cache:
                v=0
                st=i*p+1
                for pos in edges[ei]:
                    if st<=pos<st+s*p:
                        v|=sites[pos-st]
                cache[ei]=v
            return cache[ei]
        return out,total,accepts

    # Place t surplus hits, including the tail among candidate blocks.
    counts=[0]*8
    total_count=offclass=0
    for r,surplus in enumerate(combwr(range(p),t)):
        work=[]
        i=0
        while i<p:
            b=(i<p-1)+surplus.count(i)
            if b!=1 or i==p-1:
                if b:
                    work.append((i,1,b))
                i+=1
            else:
                stop=min(u for u in (*surplus,p-1) if u>i)
                work.append((i,stop-i,1))
                i=stop

        # Search order only. First a longest singleton run, thereafter
        # prefer neighboring parts when available.
        parts=[]
        while work:
            def key(u):
                i,s,b=u
                start=min((a for a,_,_ in parts),default=0)
                end=max((a+t for a,t,_ in parts),default=0)
                near=bool(parts) and (i+s==start or i==end)
                return (near,s,-len(choices(*u)[0]))
            u=max(work,key=key)
            parts.append(u)
            work.remove(u)

        # An uncovered edge excluded from the union of all future
        # options must be hit by the current option.
        domains=[]
        later=0
        for u in reversed(parts):
            opts,total,accepts=choices(*u)
            domains.append((~later,opts,accepts,(1<<len(opts))-1))
            later|=total
        domains.reverse()

        def rec(j,todo,hits):
            nonlocal total_count,offclass
            counts[j]+=1
            if j==len(parts):
                if todo:
                    raise AssertionError("remaining edge at terminal node")
                total_count+=1
                if not any(set(range(u,n+1,p))<=set(hits) for u in range(1,p+1)):
                    offclass+=1
                return
            target,opts,accepts,possible=domains[j]
            req=target&todo
            while possible:
                a=possible&-possible
                m,part=opts[a.bit_length()-1]
                need=req&~m
                if need:
                    # Discard only options missing this mandatory edge.
                    pos=(need&-need).bit_length()-1
                    allowed=accepts(pos)
                    if allowed&a:
                        raise AssertionError("inconsistent inverse index")
                    possible&=allowed
                else:
                    rec(j+1,todo&~m,hits+part)
                    possible^=a
        rec(0,(1<<len(edges))-1,())

    expected=(p-t)*p**t+(t*p**(t-1) if t else 0)
    if total_count-offclass!=expected: raise AssertionError("class count")
    print(f"p={p}, s={t}, extremizers={total_count}, off-class={offclass}",flush=True)
    choices.cache_clear()
    singles.cache_clear()


if __name__=="__main__":
    for p in list(map(int,sys.argv[1:])) or [5,7,11,13,17,19,23]:
        for t in (0,1,2): check(p,t)
    print("PASS",flush=True)
