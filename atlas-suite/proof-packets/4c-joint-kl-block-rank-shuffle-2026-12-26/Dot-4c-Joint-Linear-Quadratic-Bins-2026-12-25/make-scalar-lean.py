from fractions import Fraction
from pathlib import Path
from math import factorial
import json
D=json.loads(Path('scalar-certificate.json').read_text())
A=Fraction(D['a_lower']);Ln=Fraction(D['ln2_upper'])
out=['import Lean','set_option autoImplicit false','set_option maxRecDepth 100000',
     'set_option maxHeartbeats 20000000','namespace ScalarCertificate',
     'structure Cell where','  lnum : Nat','  lden : Nat','  hnum : Nat','  hden : Nat',
     'def expNum (H D : Int) : Int :=']
expr=[]
for k in range(10):
    term=f'{factorial(9)//factorial(k)} * (2*H)^{k} * D^{9-k}'
    expr.append(('- ' if k%2 else '+ ')+term)
out.append('  '+' '.join(expr).lstrip('+ '))
out+=['def expDen (D : Int) : Int := 362880*D^9',
      'def good (c : Cell) : Bool :=',
      '  let L : Int := c.lnum',
      '  let E : Int := c.lden',
      '  let H : Int := c.hnum',
      '  let D : Int := c.hden',
      '  let p := expNum H D',
      '  let q := expDen D',
      '  let Rn := max 0 (19*p-6*q)',
      '  let Rd := 19*q',
      f'  let An : Int := {A.numerator}',
      f'  let Ad : Int := {A.denominator}',
      '  let Nn := 2*An*E*Rd^2 + 6*L*Ad*Rd^2 + Ad*E*Rn^2',
      '  let Nd := 2*Ad*E*Rd^2',
      '  decide (0<L ∧ 0<E ∧ 0<D ∧ L*D≤H*E ∧ 2*H≤D ∧',
      '     Nn^2*100^2*D > 209^2*H*Nd^2)',
      'def adjacent (a b : Cell) : Bool := a.hnum*b.lden == b.lnum*a.hden',
      'def chain : List Cell → Bool',
      '  | [] => true',
      '  | [_] => true',
      '  | a::b::xs => adjacent a b && chain (b::xs)',
      '']
leaves=D['leaves'];names=[]
for i in range(0,len(leaves),16):
    name=f'cells{i//16}';names.append(name)
    out.append(f'def {name} : List Cell := [')
    cs=[]
    for l,h,_ in leaves[i:i+16]:
        l,h=Fraction(l),Fraction(h);cs.append(f'⟨{l.numerator},{l.denominator},{h.numerator},{h.denominator}⟩')
    out.append(',\n'.join(cs)+']')
    out.append(f'theorem {name}_good : {name}.all good = true := by decide')
    out.append(f'#print axioms {name}_good')
out+=['def allCells : List Cell := '+' ++ '.join(names),
      'theorem coverage : chain allCells = true := by decide',
      f'theorem tails_and_conversion : (1000:Nat)*{A.numerator}>209*{A.denominator} ∧',
      f' 9*10000>2*209^2 ∧ 209^2*{Ln.denominator}>251^2*{Ln.numerator} := by decide',
      '#print axioms coverage','#print axioms tails_and_conversion','end ScalarCertificate']
Path('ScalarCertificate.lean').write_text('\n'.join(out)+'\n',encoding='utf-8')
