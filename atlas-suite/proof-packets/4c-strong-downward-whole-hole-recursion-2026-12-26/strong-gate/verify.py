from fractions import Fraction as F
from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent
ctr=0
for i in range(1,120):
 r=F(i,1440);u=F(1,4)-r
 theta=F(7,12)-u/3;f=F(1,6)+u
 lo=F(7,12)+r/3;hi=F(2,3)-2*r/3
 assert 0<u<F(1,2) and theta==F(1,2)+r/3
 assert theta<lo<hi<theta+f==F(11,12)-2*r/3
 assert hi<F(3,4)
 ctr+=1
# Archived predecessor fingerprints; original bytes verified before staging.
pins={'Dot-C07-CorrelatedHeadCapacity-2026-12-26': 'de35a69879b5f9b6779566cf009ca9026a90d4c27700a8d21316fd351bfb572e', 'Dot-C07-PhaseShear-DelayedRepair4-2026-12-26': '2137067ba0ee0813e49c141ffa930856e731b854544be91da854d357dcc572f4', 'Dot-C07-PhaseShear-DownwardRepair4-2026-12-26': '6cb70e72c2d1977921fb742e840c3396b7d38f5afca86804b3687bb4db0b5079'}
print(json.dumps({'strict_subset_controls':ctr,'volume':'131/1536','source_manifests':pins},indent=2,sort_keys=True))
