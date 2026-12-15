"""Generate logarithmic bounds or preflight the finite [2^14,2^15) grids.

Every bound in bands is checked by the Lean logarithm proof.  The optional
scan is only a diagnostic. Accepted grid proofs use decide +kernel.
"""
from pathlib import Path
from math import gcd
import argparse

bands = [
    (16384,17496,1944,2916,864,81),
    (17496,18432,1536,2304,729,72),
    (18432,19683,1296,2048,648,64),
    (19683,20736,1024,1728,486,48),
    (20736,23328,972,1458,432,48),
    (23328,24576,648,972,288,27),
    (24576,26244,576,864,243,24),
    (26244,27648,432,729,216,24),
    (27648,31104,384,576,192,18),
    (31104,32768,256,432,128,12),
]

def rows(band):
    lo,hi,two,odd,rest,active=band
    for a in range(2,odd):
        for r in range(12):
            if not r%4 or (a%2 and r%2):
                continue
            if a*r%3==0:
                if a>=active:continue
            elif a%9 not in (1,8) or a>=(odd if a%2 else two if a%4==2 and r%2 else rest):
                continue
            yield a,range(lo+(r-lo)%12,hi,12)

def scan(band):
    from sieve16 import Q,G,reject
    totals=[0]*6
    fails=[]
    for a,bs in rows(band):
        for b in bs:
            n=a*a*b**3
            assert n<2**66
            M=n*n-1
            g=gcd(M,Q)
            totals[0]+=1
            if M%(g*g):totals[1]+=1
            elif reject(n-1):totals[2]+=1
            elif reject(n+1):totals[3]+=1
            elif reject(n-1,G):totals[4]+=1
            elif reject(n+1,G):totals[5]+=1
            else:fails.append((a,b))
    print('total filter left right deep-left deep-right',totals,'exceptions',fails[:50],len(fails))

def exponents(a):
    i=j=0
    while a%2==0:a//=2;i+=1
    while a%3==0:a//=3;j+=1
    assert a==1
    return f'(i:={i}) (j:={j})'

def generate():
    src=Path('JSP300')
    base="""import JSP300.Sieve15Base

namespace Erdos364.Sieve.Mid
open Low (Slice grid)

def slices : List Slice := [
"""
    base+=',\n'.join('  ⟨'+','.join(map(str,w))+'⟩' for w in bands)+']\n'
    base+="""
/-- The exact finite grid condition, with no analytic dependencies. -/
def Grids : Prop :=
  ∀ w ∈ slices, ∀ i, i < (w.odd+7)/8 → grid w i = true

end Erdos364.Sieve.Mid
"""
    (src/'Sieve14Base.lean').write_text(base)
    h= (src/'Sieve15Limits.lean').read_text()
    s=h[:h.index('  rcases hw with rfl')]
    cases='  rcases hw with '+'|'.join(['rfl']*len(bands))
    s=s.replace('import JSP300.Sieve15Base','import JSP300.Sieve14Input\nimport JSP300.Sieve14Base')
    s=s.replace('namespace Erdos364.Sieve.Low','namespace Erdos364.Sieve.Mid\nopen Low (Slice)')
    s=s.replace('32768 ≤ b','16384 ≤ b').replace('b < 65536','b < 32768')
    s=s.replace('10.607','10.12').replace('1200000','2400000')+cases+'\n'
    for lo,hi,two,odd,other,act in bands:
        s+='  · intro a b hb r s h\n'
        s+=f'    have hlog := logcut hb {exponents(lo)} (by decide)\n'
        s+='    constructor\n    · intro hs; subst s\n'
        s+='      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha\n'
        for top in (two,odd,other):
            s+=f'      · have := logcut ha {exponents(top)} (by decide)\n        norm_num at this hlog\n        linarith\n'
        s+='    · intro hs hr; subst s\n      by_contra! ha\n'
        s+=f'      have := logcut ha {exponents(act)} (by decide)\n      norm_num at this hlog\n'
        s+='      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]\n'
    tail=h[h.index('theorem band_valid'):]
    tail=tail.replace('frame : FrameEstimate','budget14 : Budget14').replace('32768','16384')
    tail=tail.replace('(i:=15)','(i:=14)').replace('budget frame h f','budget14 h f')
    tail=tail.replace('  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl',cases)
    tail=tail.replace('end Erdos364.Sieve.Low','end Erdos364.Sieve.Mid')
    (src/'Sieve14Limits.lean').write_text(s+'\n'+tail)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--generate',action='store_true')
    ap.add_argument('--scan',type=int,choices=range(len(bands)))
    args=ap.parse_args()
    if args.generate:generate()
    elif args.scan is not None:scan(bands[args.scan])
    else:
        counts=[sum(len(bs) for _,bs in rows(w)) for w in bands]
        print('grid sizes',counts,'total',sum(counts))
