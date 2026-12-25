from fractions import Fraction
from pathlib import Path
import hashlib, json, random
log=lambda x: x.bit_length()-1 if x else 0
def constants(D):
    u=(1<<112)*(D+1)**21
    ke=524288*u**4
    g=4864*((1<<42)*ke**10)**12
    kc=524288*u*g
    sd=4096*g*g
    return 4*kc, log(sd*(log((1<<64)*kc)+2))+5, log(2*sd)+2
budget=1
checks=0
for D in range(2,129):
    i,b,s=constants(D)
    d=D-1
    f=i//(D*d)+1
    assert i<=f*D*d
    assert Fraction(1,D)+Fraction(f,i)>=Fraction(1,d)
    assert Fraction(1,D)+Fraction(f-1,i)<=Fraction(1,d)
    assert i <= (1<<62763)*D**10101
    assert f <= (1<<62765)*D**10099
    assert max(b,s)<=(1<<18)*(log(D)+1)
    budget += b+f*s
    assert budget<=(1<<62785)*D**10100*(log(D)+1)
    assert budget<=(1<<62785)*D**10101
    assert (1<<62785)*D**10101 < (1<<66822)*D**10102
    checks += 9
rng=random.Random(142)
for _ in range(5000):
    d=rng.randrange(1,4096); i=rng.randrange(1,1<<64); D=d+1
    f=i//(D*d)+1; k=rng.randrange(f+1)
    assert Fraction(1,D)+Fraction(k+1,i)==(Fraction(1,D)+Fraction(k,i))+Fraction(1,i)
    assert Fraction(1,D)+Fraction(f,i)>Fraction(1,d)
    checks+=2
# failure controls: floor-only budget fails crossing, missing d denominator fails for d>1
assert Fraction(1,4)+Fraction(1//12,1)<Fraction(1,3)
assert Fraction(1,4)+Fraction(12//(4*3)-1,12)<Fraction(1,3)
assert 3**10101 <= 2**16162
result={'checks':checks+1,'exact_stage_range':[2,128],'random_fraction_cases':5000,'negative_controls':2,'note':'finite checks of arithmetic and counting transitions only; asymptotic theorem is supplied by Lean'}
Path('replay.json').write_text(json.dumps(result,indent=2))
print(result)
