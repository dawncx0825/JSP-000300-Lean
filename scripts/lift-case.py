"""Emit proposed inverses. The Lean proof checks every value, including the cap."""
from pathlib import Path
from math import gcd,isqrt
import sys
b,T=map(int,sys.argv[1:])
e=109-b%2-10*(b%3==0)-(b>=16)-(b>=16384)
H=(2**e-1)//b**3+1
C=isqrt(H//(T+1)**3)
g=gcd(b**3,9)
m=b**3//g
U=[pow((9//g)*r**8,-1,m) if gcd(r,b)==1 else 0 for r in range(b)]
# c >= 1 for every relevant class.
f=1
while (f*m)**3<=H:f+=1
body=',\n  '.join(','.join(map(str,U[i:i+10])) for i in range(0,b,10))
name='CubicCase'+str(b)
Path('JSP300/'+name+'.lean').write_text(f'''import JSP300.CubicBridge
import JSP300.Sieve14Tight

-- Generated with scripts/lift-case.py {b} {T}.
namespace Erdos364.Lift.Case{b}
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000

private def inverses : List ℕ := [
  {body}]

private theorem ok :
    lanes {b} {T} {H} {g} {m} {C} {f} 0 inverses = true := by
  decide +kernel

theorem checked : Tail {b} {T} (Sieve.Mid.limit {b}) := by
  have h : Sieve.Mid.limit {b} = {H} := by decide +kernel
  rw [h]
  intro n a c d ht ha hc hh hd
  exact tail (by decide) (by decide) (by decide) ok ht ha hc hh hd

end Erdos364.Lift.Case{b}
#print axioms Erdos364.Lift.Case{b}.checked
''')
print(name,H,C,g,m,f)
