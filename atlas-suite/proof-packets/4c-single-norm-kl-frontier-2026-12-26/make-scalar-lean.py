from fractions import Fraction
from pathlib import Path
from math import factorial
import json
D=json.loads(Path('scalar-certificate.json').read_text())
A=Fraction(D['a_lower']);Ln=Fraction(D['ln2_upper'])
out=['import Lean','set_option autoImplicit false','set_option maxRecDepth 100000',
     'set_option maxHeartbeats 20000000','namespace SingleScalarCertificate',
     'structure Cell where','  lnum : Nat','  lden : Nat','  hnum : Nat','  hden : Nat',
     'def expNum (H D : Int) : Int :=']
expr=[]
for k in range(12):
    term=f'{factorial(11)//factorial(k)} * H^{k} * D^{11-k}'
    expr.append(('- ' if k%2 else '+ ')+term)
out.append('  '+' '.join(expr).lstrip('+ '))
out+=['def expDen (D : Int) : Int := 39916800*D^11',
      'def good (c : Cell) : Bool :=',
      '  let L : Int := c.lnum',
      '  let E : Int := c.lden',
      '  let H : Int := c.hnum',
      '  let D : Int := c.hden',
      '  let p := expNum H D',
      '  let q := expDen D',
      '  let Rn := max 0 (5809*p-4191*q)',
      '  let Rd := 5809*q',
      f'  let An : Int := {A.numerator}',
      f'  let Ad : Int := {A.denominator}',
      '  let Nn := 2*An*E*Rd^2 + 4*L*Ad*Rd^2 + Ad*E*Rn^2',
      '  let Nd := 2*Ad*E*Rd^2',
      '  decide (0<L ∧ 0<E ∧ 0<D ∧ L*D≤H*E ∧ 4*H≤5*D ∧',
      '     Nn^2*10000^2*D > 20859^2*H*Nd^2)',
      'def adjacent (a b : Cell) : Bool := a.hnum*b.lden == b.lnum*a.hden',
      'def chain : List Cell → Bool',
      '  | [] => true',
      '  | [_] => true',
      '  | a::b::xs => adjacent a b && chain (b::xs)',
      '']
leaves=D['leaves'];names=[]
for i in range(0,len(leaves),24):
    name=f'cells{i//24}';names.append(name)
    out.append(f'def {name} : List Cell := [')
    cs=[]
    for l,h,_ in leaves[i:i+24]:
        l,h=Fraction(l),Fraction(h);cs.append(f'⟨{l.numerator},{l.denominator},{h.numerator},{h.denominator}⟩')
    out.append(',\n'.join(cs)+']')
    out.append(f'theorem {name}_good : {name}.all good = true := by decide')
    out.append(f'#print axioms {name}_good')
out+=['def allCells : List Cell := '+' ++ '.join(names),
      'theorem coverage : chain allCells = true := by decide',
      f'theorem tails_and_conversion : (100000:Nat)*{A.numerator}>20859*{A.denominator} ∧',
      f' 5*10000^2>20859^2 ∧ 20859^2*{Ln.denominator}>25054^2*{Ln.numerator} := by decide',
      '#print axioms coverage','#print axioms tails_and_conversion','end SingleScalarCertificate']
Path('ScalarCertificate.lean').write_text('\n'.join(out)+'\n',encoding='utf-8')
