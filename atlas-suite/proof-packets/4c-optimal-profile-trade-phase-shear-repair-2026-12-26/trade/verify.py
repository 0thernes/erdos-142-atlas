from fractions import Fraction as F
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
M=12;h=F(1,24);cover=[F(0)]*(2*M)
rows={(0,4):F(1,12),(0,6):F(1,4),(1,3):F(1,12),(1,7):F(1,4),
      (2,2):F(1,12),(3,7):F(1,12),(4,6):F(1,12),(5,5):F(1,12)}
caps={i:F(1,6) for i in range(8,12)}
caps.update({M+i:F(1,12) for i in range(4)})
for (i,j),w in rows.items():
 assert i+j+2<=M and w>=0
 cover[i]+=w;cover[j]+=w;cover[M+i+j]+=w/2;cover[M+i+j+1]+=w/2
for i,w in caps.items():cover[i]+=w
obj=[8*h]*M+[4*h]*M
for i in list(range(2,6))+list(range(8,12)):obj[i]-=4*h
for i in range(M):obj[M+i]-=2*h if i<4 else h
assert cover==obj
assert sum(rows.values())==sum(caps.values())==1
assert 1-8*F(7,24)+sum(rows.values())+sum(caps.values())/2==F(1,6)
source_manifest='caf68e7aba6762615edc72a241533bfd55c8f0627e7880bbf973fb8f42f5669f'
print(json.dumps({'rows':len(rows),'caps':len(caps),'coverage_coordinates':len(cover),'bound':'1/6+8D','source_manifest':source_manifest},indent=2,sort_keys=True))
