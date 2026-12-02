# AI-assisted working document, not peer-reviewed.
# Prepared for the user by claude-sonnet-5-5 (delta update, delta reader astra), 2026-12-01 PT.
# Own recount of lab/astra_donor_replay: abrupt junctions between the two period-28 maximizers at cutoff 27.
# Inputs are the two canonical words printed in that README (read-only data). Variant (cutoff 27); not #142 itself.
A="0000000000000011011000011011"; B="0000010001100010000010100101"
W=(A,B)
def bit(p,x):
    w=W[0] if p<28 else W[1]
    return w[(x+p)%28]=="1"
def crossing(lp,rp):
    cnt=0
    for d in range(1,28):
        for a in range(-2*d,0):
            t=(a,a+d,a+2*d)
            ok=True
            for x in t:
                if not (bit(lp,x) if x<0 else bit(rp,x)): ok=False;break
            if ok: cnt+=1
    return cnt
fam=lambda p:0 if p<28 else 1
rows={}
for lp in range(56):
    for rp in range(56):
        rows.setdefault((fam(lp),fam(rp)),[]).append(crossing(lp,rp))
tot_legal_same=0
for k in sorted(rows):
    v=rows[k]; print(k,"pairs",len(v),"legal",sum(1 for c in v if c==0),"min",min(v),"max",max(v),"sum",sum(v))
print("same-family legal:",sum(sum(1 for c in rows[k] if c==0) for k in [(0,0),(1,1)]))
# trivial same-phase continuations
print("legal with left==right phase:",sum(1 for p in range(56) if crossing(p,p)==0))
