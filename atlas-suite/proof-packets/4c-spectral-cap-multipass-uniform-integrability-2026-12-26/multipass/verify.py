from itertools import product
from random import Random
import json
rng=Random(142160)
def has_ap(S):
    return any((a+c)%2==0 and (a+c)//2 in S for a in S for c in S if a<c)
def roth(Q):
    return max(len(S) for bits in product((0,1),repeat=Q) if not has_ap(S:={i for i,b in enumerate(bits) if b}))
r3=roth(9); assert r3==5
D=4; B=3; Q=9; words=list(product(range(B),repeat=D)); tests=[]; tracechecks=0; wordchecks=0
for kind in ('random','forward-backward','repeated','unqueried','empty'):
    for trial in range(8):
        good=trial%2==0 and kind not in ('unqueried','empty')
        if kind=='random': schedule=list(range(D))+[rng.randrange(D) for _ in range(4)];rng.shuffle(schedule)
        elif kind=='forward-backward':schedule=list(range(D))+list(reversed(range(D)))
        elif kind=='repeated':schedule=[0,0,1,3,2,2,0,1]
        elif kind=='unqueried':schedule=[0,0,2,0,2]
        else:schedule=[]
        # Two states; good fixtures restrict every read digit to {0,1}, a carry-free product.
        transitions=[[[[b for b in range(2) if (not good or a<2) and rng.randrange(4)!=0] for a in range(B)] for _ in range(2)] for j in schedule]
        boundaries=[j for j in range(1,len(schedule)) if schedule[j]//2!=schedule[j-1]//2]
        R=1+len(boundaries) if schedule else 0
        boundaries=[0]+boundaries+([len(schedule)] if schedule else [])
        traces={}; accepted=set()
        for word in words:
            paths=[(0,)]
            for j,pos in enumerate(schedule):paths=[path+(b,) for path in paths for b in transitions[j][path[-1]][word[pos]]]
            for path in paths:
                if path[-1]!=0:continue
                tr=tuple(path[j] for j in boundaries)
                traces.setdefault(tr,set()).add(word);accepted.add(word)
            wordchecks+=1
        for tr,S in traces.items():
            P={w[:2] for w in S};Qset={w[2:] for w in S}
            assert S=={a+b for a in P for b in Qset}
            if good:
                assert not has_ap({a[0]+3*a[1] for a in P})
                assert not has_ap({a[0]+3*a[1] for a in Qset})
                assert len(S)<=r3*r3
            tracechecks+=1
        if good:
            assert not has_ap({sum(a*3**i for i,a in enumerate(word)) for word in accepted})
            assert len(accepted)<=2**(R+1)*r3*r3
        # Explicit pass bound when schedule is two monotone passes.
        if kind=='forward-backward':assert R+1<=3*2*2
        tests.append(dict(kind=kind,trial=trial,good=good,runs=R,traces=len(traces),accepted=len(accepted)))
adaptive_traces=0;adaptive_wordchecks=0
for trial in range(12):
    # Each state/layer has its own query position. Include a base sweep so all
    # good fixtures read all digits, then state-dependent revisits.
    good=trial%2==0
    pos=[[0,0],[1,1],[2,2],[3,3]]+[[rng.randrange(D),rng.randrange(D)] for _ in range(3)]
    L=len(pos)
    T=[[[[b for b in range(2) if (not good or a<2) and rng.randrange(4)!=0] for a in range(B)] for _ in range(2)] for _ in range(L)]
    traces={};accepted=set()
    for word in words:
        paths=[(0,)]
        for j in range(L):paths=[path+(b,) for path in paths for b in T[j][path[-1]][word[pos[j][path[-1]]]]]
        for path in paths:
            if path[-1]!=0:continue
            labels=tuple(pos[j][path[j]]//2 for j in range(L))
            cuts=(0,)+tuple(j for j in range(1,L) if labels[j]!=labels[j-1])+(L,)
            tr=(cuts,tuple(labels[j] for j in cuts[:-1]),tuple(path[j] for j in cuts))
            traces.setdefault(tr,set()).add(word);accepted.add(word)
        adaptive_wordchecks+=1
    for tr,S in traces.items():
        P={w[:2] for w in S};Qset={w[2:] for w in S}
        assert S=={a+b for a in P for b in Qset}
        if good:
            assert not has_ap({a[0]+3*a[1] for a in P});assert not has_ap({a[0]+3*a[1] for a in Qset})
        adaptive_traces+=1
    if good:assert not has_ap({sum(a*3**i for i,a in enumerate(word)) for word in accepted})
print(json.dumps(dict(adaptive_traces=adaptive_traces,adaptive_wordchecks=adaptive_wordchecks,r3_9=r3,wordchecks=wordchecks,tracechecks=tracechecks,tests=tests),sort_keys=True,indent=2))
