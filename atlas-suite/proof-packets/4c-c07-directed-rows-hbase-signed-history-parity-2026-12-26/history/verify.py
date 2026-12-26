from itertools import product, combinations
from functools import lru_cache
from math import comb
from fractions import Fraction as F
from pathlib import Path
import hashlib,json,argparse
P=Path(__file__).resolve().parent
def safe_pair(a,b,shifts):
    d=0;started=False
    for x,y,s in zip(a,b,shifts):
      if not started:
        if x==y:continue
        assert x==0 and y==1
        started=True;d=1;continue
      if d==1 and ((s==0 and x==y==1) or (s==1 and x==1 and y==0)):return True
      d+=y-x
    return False
def markers(h,shifts):
    k=0;a=set();b=set()
    for i,(x,s) in enumerate(zip(h,shifts)):
       if x:
          k+=1;a.add((i,k))
          if s==0:b.add((i,k-1))
       elif s==1:b.add((i,k))
    assert a.isdisjoint(b)
    return a,b
def graph(shifts):
    hs=list(product(range(2),repeat=len(shifts)));N=len(hs);nb=[0]*N
    marks=[markers(h,shifts) for h in hs];controls=0
    for i,a in enumerate(hs):
       for j in range(i+1,N):
          if safe_pair(a,hs[j],shifts):
              nb[i]|=1<<j;nb[j]|=1<<i
              assert marks[i][0]&marks[j][1]
          controls+=1
    w=[2**(len(shifts)-sum(a)) for a in hs]
    return hs,nb,w,controls
def iterbits(x):
    while x:
       bit=x&-x;yield bit.bit_length()-1;x^=bit
def up(a,t,h):
    q=2 if any(x%2 and i for x,i in zip(a,h)) else 1
    b=tuple(q*x//((-2)**i) for x,i in zip(a,h))
    return b,(q*t+sum(y for y,i in zip(b,h) if i))%2
def head_feasible(hist,shifts):
    first=next((i for i,h in enumerate(zip(*hist)) if len(set(h))>1),None)
    if first is None:return False
    h=tuple(v[first] for v in hist)
    if sum(h)!=1:return False
    mid=h.index(1);order=[i for i in range(3) if i!=mid]+[mid]
    hist=[hist[i] for i in order];a=(1,1,-2);t=0
    for s,h in zip(shifts,zip(*hist)):
        lo=hi=0
        for x,j in zip(a,h):
            l,r=((0,6),(6,9))[j] if s==0 else ((2,8),(8,11))[j]
            lo+=min(x*l,x*r);hi+=max(x*l,x*r)
        target=6*t+12*((lo-6*t)//12+1)
        if target>=hi:return False
        a,t=up(a,t,h)
    return True
def automaton(hist,shifts):
    first=next((i for i,h in enumerate(zip(*hist)) if len(set(h))>1),None)
    if first is None:return False
    h=tuple(v[first] for v in hist)
    if sum(h)!=1:return False
    mid=h.index(1);order=[i for i in range(3) if i!=mid]+[mid]
    hist=[hist[i] for i in order]
    k=[0,0,0]
    for s,h in zip(shifts,zip(*hist)):
       if k[2]-k[0]==k[2]-k[1]==1:
          if (s==0 and sum(h)==3) or (s==1 and sum(h)==2):return False
       k=[x+y for x,y in zip(k,h)]
    return True
def triples(hs,nb,sh):
    out={};total=0;tests=0
    for i in range(len(hs)):
      for j in iterbits(nb[i]&~((1<<(i+1))-1)):
        for k in iterbits(nb[i]&nb[j]&~((1<<(j+1))-1)):
           tests+=1
           feasible=head_feasible((hs[i],hs[j],hs[k]),sh)
           assert feasible==automaton((hs[i],hs[j],hs[k]),sh)
           if feasible:
              total+=1
              for x,y,z in [(i,j,k),(i,k,j),(j,k,i)]:
                out[(x,y)]=out.get((x,y),0)|(1<<z)
    return out,total,tests
def exact_clique(nb,w,forbidden=None):
    N=len(w);best=0;bestset=0;nodes=0
    def color(P):
        order=[];ub=[];total=0;rest=P
        while rest:
           color=rest;cw=0
           while color:
               v=max(iterbits(color),key=lambda z:(w[z],(nb[z]&rest).bit_count()))
               bit=1<<v;rest^=bit;color^=bit;color&=~nb[v]
               cw=max(cw,w[v]);order.append(v);ub.append(total+cw)
           total+=cw
        return order,ub
    def expand(P,score,S):
       nonlocal best,bestset,nodes
       nodes+=1
       if score>best:best=score;bestset=S
       if not P:return
       order,ub=color(P)
       for v,b in zip(reversed(order),reversed(ub)):
           if score+b<=best:return
           bit=1<<v
           Q=P&nb[v]
           if forbidden:
             for u in iterbits(S):Q&=~forbidden.get((min(u,v),max(u,v)),0)
           expand(Q,score+w[v],S|bit)
           P^=bit
    expand((1<<N)-1,0,0)
    return best,bestset,nodes
def independent_dp(nb,w,forbidden):
    @lru_cache(None)
    def f(P,S):
        if P==0:return 0
        v=(P&-P).bit_length()-1; bit=1<<v
        Q=P&nb[v]
        for u in iterbits(S):Q&=~forbidden.get((min(u,v),max(u,v)),0)
        return max(f(P^bit,S),w[v]+f(Q,S|bit))
    return f((1<<len(w))-1,0)
def verify():
    rows=[];tot_controls=0;trip_tests=0;total_nodes=0;dp_checks=0
    full_local_controls=0
    for k in product(range(6),repeat=3):
      a=(1,1,-2);t=0
      for z in range(max(k)):
        a,t=up(a,t,tuple(int(x>z) for x in k))
      for s in range(3):
        I=(((0,6),(6,9)),((2,8),(8,11)),((3,9),(9,12)))[s]
        for h in product(range(2),repeat=3):
           lo=sum(min(x*I[i][0],x*I[i][1]) for x,i in zip(a,h))
           hi=sum(max(x*I[i][0],x*I[i][1]) for x,i in zip(a,h))
           target=6*t+12*((lo-6*t)//12+1)
           feasible=target<hi
           expected=not(k[2]-k[0]==k[2]-k[1]==1 and ((s==0 and sum(h)==3) or(s==1 and sum(h)==2)))
           assert feasible==expected
           full_local_controls+=1
    for d in range(1,7):
       rec=[]
       for sh in product((0,1),repeat=d):
          hs,nb,w,controls=graph(sh);tot_controls+=controls
          pair,S,pnodes=exact_clique(nb,w)
          T,nt,tc=triples(hs,nb,sh);trip_tests+=tc
          full,U,fnodes=exact_clique(nb,w,T);total_nodes+=pnodes+fnodes
          assert full<=pair<=max(comb(d,k)*2**(d-k) for k in range(d+1))
          # Every selected pair is safe; every selected distinct triple
          # has no negative-first-divergence head route.
          for i,j in combinations(iterbits(U),2):assert nb[i]>>j&1
          for i,j,k in combinations(iterbits(U),3):assert not head_feasible((hs[i],hs[j],hs[k]),sh)
          assert sum(w[i] for i in iterbits(U))==full
          if d<=4:
            assert independent_dp(nb,w,{})==pair
            assert independent_dp(nb,w,T)==full
            dp_checks+=2
          rec.append(dict(shifts=sh,pair=pair,full=full,pair_nodes=pnodes,full_nodes=fnodes,
                          triple_edges=nt,triple_tests=tc,witness=[hs[i] for i in iterbits(U)]))
       row=dict(d=d,max_pair=max(x['pair'] for x in rec),max_full=max(x['full'] for x in rec),schedules=rec)
       rows.append(row)
    for row in rows:
       d=row['d'];assert row['max_full']**2<2**(3*d)
    # Skew set-pair bounds of fixed rank groups on the actual optimal witnesses.
    skew_checks=0
    for row in rows:
      d=row['d']
      for rec in row['schedules']:
        sh=rec['shifts'];e=sum(sh);g={}
        for h in rec['witness']:
          u=sum(x for x,s in zip(h,sh) if s==0);v=sum(x for x,s in zip(h,sh) if s==1)
          g[u,v]=g.get((u,v),0)+1
        for (u,v),count in g.items():
          assert count<=comb(e+2*u,u+v);skew_checks+=1
    # Parent original manifest verified separately in private source audit.
    m="085e462e4e7c3b824a3e1ac0cb38ed6a45509454e1a5fd6586c0c27bd814691a"
    return dict(rows=rows,pair_controls=tot_controls,trip_tests=trip_tests,search_nodes=total_nodes,
                independent_dp_checks=dp_checks,skew_checks=skew_checks,parent_manifest=m,
                full_local_controls=full_local_controls,scope='exact enumerations all S/E schedules d<=6; no claim larger d or arbitrary terminals beyond pair/triple mask model')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--compare');args=p.parse_args()
    j=verify()
    if args.compare:assert json.loads(json.dumps(j))==json.loads(Path(args.compare).read_text(encoding='utf-8-sig'))
    print(json.dumps(j,indent=2,sort_keys=True))
