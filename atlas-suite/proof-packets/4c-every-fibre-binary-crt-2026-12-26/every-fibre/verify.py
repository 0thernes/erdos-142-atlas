from random import Random
from itertools import product
import json
rng=Random(20261226)
def run(B,S,m,H,add,neg,zero,random,rect=True):
    a=next(a for a in S if a+B//2 in S);b=a+B//2
    u=next(u for u in S if u+1 in S);v=u+1
    X=(b,u,a,v);Y=(a,v,b,u);Z=(b,v,a,u);W=(a,u,b,v)
    f=[{v:random() for v in S} for i in range(4*m)]
    def score(j,w):
        s=zero
        for i,v in enumerate(w):s=add(s,f[4*j+i][v])
        return s
    Ts=[]
    for j in range(m):
        base=score(j,Y);opts=(X,Y,Z,W) if rect else product(S,repeat=4)
        Ts.append({add(score(j,w),neg(base)):w for w in opts})
    states={zero:{}};skip=[]
    for j,T in enumerate(Ts):
        new={}
        for t,rep in states.items():
          for u,w in T.items():new[add(t,u)]={**rep,j:w}
        if set(new)==set(states):
            skip.append(j)
        else:states=new
    R=len(states);g=len(skip)
    if 2**g<=R*R:return 0
    ds=[];es=[]
    for j in skip:
      base=score(j,Y)
      ds.append(add(score(j,X),neg(base)));es.append(add(score(j,Z),neg(base)))
    sums={(zero,zero):0};found=None
    for j,(d,e) in enumerate(zip(ds,es)):
      new={}
      for (a,b),mask in sums.items():
       key=(add(a,d),add(b,e));other=sums.get(key)
       if other is not None:found=(mask|(1<<j),other);break
       if key in new:found=(mask|(1<<j),new[key]);break
       new[key]=mask|(1<<j)
      if found:break
      sums.update(new)
    assert found
    U,V=found;eps=[(U>>i&1)-(V>>i&1) for i in range(g)]
    assert any(eps)
    s=zero
    for j,e in zip(skip,eps):
      if e==-1:s=add(s,ds[skip.index(j)]) # signed swapped middle is X
    count=0
    for t in states:
      ws=[[],[],[]];rep=states[add(t,neg(s))]
      for j in range(m):
        if j in rep: rows=(rep[j],)*3
        elif j in skip:
          e=eps[skip.index(j)];rows=(X,Y,Z) if e==1 else ((Y,X,W) if e==-1 else (Y,)*3)
        else:rows=(Y,)*3
        for r,w in zip(ws,rows):r.extend(w)
      vals=[sum(x*B**j for j,x in enumerate(w)) for w in ws]
      assert vals[0]+vals[2]==2*vals[1] and vals[0]!=vals[2]
      assert len({tuple(sorted(w)) for w in ws})==1
      for w in ws:
        z=zero
        for j in range(m):z=add(z,add(score(j,w[4*j:4*j+4]),neg(score(j,Y))))
        assert z==t
      count+=1
    return count
n=0;trials=0
for _ in range(80):
  B=rng.choice((2,4,6,8));S=set(rng.sample(range(B),rng.randrange(B//2+1,B+1)))
  H=rng.randrange(2,18);m=H+10
  n+=run(B,S,m,H,lambda a,b:(a+b)%H,lambda a:-a%H,0,lambda:rng.randrange(H));trials+=1
for _ in range(80):
  B=rng.choice((2,4,6,8));S=set(rng.sample(range(B),rng.randrange(B//2+1,B+1)))
  k=rng.randrange(1,8);m=3*k+2
  n+=run(B,S,m,2**k,lambda a,b:a^b,lambda a:a,0,lambda:rng.randrange(2**k));trials+=1
for _ in range(15):
  B=4;S=set(range(B));H=5
  n+=run(B,S,H+10,H,lambda a,b:(a+b)%H,lambda a:-a%H,0,lambda:rng.randrange(H),False);trials+=1
assert n>0
print(json.dumps({'trials':trials,'actual_selected_score_target_APs':n,'status':'PASS'},indent=2))
