"""Compare extension probes with exhaustive search, and two independent DFA minimizations."""
from pathlib import Path
import json

def check(b, row):
    if not b:
        raise ValueError(row)

def clean(S,k,D):
    return not any(all(x+i*d in S for i in range(1,k))
                   for x in S for d in range(1,D+1))

def probes():
    count=errors=0
    for k in range(3,10):
        for D in range(1,9):
            for w in range(D):
                predicted=w<=(k-2)*(D-w)
                exact=True
                for mask in range(1<<(w+1)):
                    S={j for j in range(w+1) if mask>>j&1}
                    if not clean(S,k,D):continue
                    for i in range(w+1):
                        ok=clean(S|{i+j*D for j in range(1,k)},k,D)
                        if (i not in S)!=ok:
                            exact=False
                            errors+=1
                        count+=1
                check(exact==predicted,(k,D,w,exact))
                if not predicted:
                    S={w-j*(D-w) for j in range(k-1)}
                    check(0 not in S and clean(S,k,D) and
                          not clean(S|{j*D for j in range(1,k)},k,D),('sharpness',S))
    return dict(tested=count,false_positives_beyond_threshold=errors)

def classes(k,D):
    W=(k-1)*D
    full=(1<<W)-1
    forbidden=[sum(1<<(j*d-1) for j in range(1,k)) for d in range(1,D+1)]
    states={0:0}
    queue=[0]
    edges=[]
    for m in queue:
        nxt=[]
        for b in (0,1):
            if b and any(m&f==f for f in forbidden):
                nxt.append(-1)
                continue
            y=(m*2+b)&full
            if y not in states:
                states[y]=len(queue)
                queue.append(y)
            nxt.append(states[y])
        edges.append(nxt)
    # Moore refinement. Slot -1 represents rejection.
    ids=[0]*len(queue)+[-1]
    for t in range(W+1):
        table={}
        new=[table.setdefault((ids[i],ids[a],ids[b]),len(table))
             for i,(a,b) in enumerate(edges)]+[-1]
        if ids==new:break
        ids=new
    else: raise RuntimeError('unstable')
    # Independently classify by the inclusion-minimal future portions of crossing APs.
    rules=[]
    for d in range(1,D+1):
        for start in range((k-1)*d):
            times=[j*d-start for j in range(k)]
            rules.append((sum(1<<-x for x in times if x<=0),
                          sum(1<<(x-1) for x in times if x>0)))
    rules.sort(key=lambda uv:uv[1].bit_count())
    profiles={}
    live=set()
    for m,group in zip(queue,ids):
        minimal=[]
        bits=0
        for u,v in rules:
            if m&u==u:
                bits|=u
                if not any(f&v==f for f in minimal): minimal.append(v)
        live.add(bits)
        check(profiles.setdefault(tuple(sorted(minimal)),group)==group,'merged distinct classes')
    check(len(profiles)==len(table),'non-minimal')
    width=(k-2)*D//(k-1)+1
    winners={ids[i] for m,i in states.items() if m<1<<width}
    lower=sum(1 for m in states if m<1<<width)
    check(lower==len(winners) and lower<=len(table)<=len(live)<=len(queue),'bound')
    return dict(k=k,D=D,width=width,lower=lower,residuals=len(table),live_masks=len(live),
                raw=len(states),max_distinguishing_length=t)

if __name__=='__main__':
    result=dict(probes=probes(),automata=[])
    print(result['probes'],flush=True)
    for k in range(3,10):
        for D in range(1,1+16//(k-1)):
            row=classes(k,D)
            print(row,flush=True)
            result['automata'].append(row)
    Path(__file__).with_name('finite.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8',newline='\n')
