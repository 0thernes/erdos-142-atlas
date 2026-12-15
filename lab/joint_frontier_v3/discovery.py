from pysat.solvers import Cadical195
from pysat.card import CardEnc
from math import log
import json
def seek(k,l,h,c,slots,lim=60000):
    v=l
    with Cadical195() as s:
        for a in range(l):
            for d in range(1,(l-1-a)//(k-1)+1):
                s.add_clause([-1-a-i*d for i in range(k)])
        for x in range(h):
            opt=[x+1] if x<l else []
            for i in slots:
                for d in range(1,h):
                    if x-i*d<0 or x+(k-1-i)*d>=h:break
                    others=[x+(j-i)*d for j in range(k) if j!=i]
                    if max(others)>=l:continue
                    v+=1
                    opt.append(v)
                    for y in others:s.add_clause([-v,y+1])
            s.add_clause(opt)
        if c<l:s.append_formula(CardEnc.atmost(list(range(1,l+1)),bound=c,top_id=v))
        s.conf_budget(lim)
        r=s.solve_limited()
        if r:return [x-1 for x in s.get_model() if 0<x<=l]
        return r

if __name__=='__main__':
    from pathlib import Path
    for k,record in json.loads(Path(__file__).with_name('tables.json').read_text()).items():
        k=int(k)
        for l,h,A in record['rows']:
            ans=seek(k,l,h,len(A),[0,k-1],100000)
            print(k,l,h,"limit",len(A),"witness",ans,flush=True)
