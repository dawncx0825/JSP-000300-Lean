"""Exact residue-class counts, continuous estimates for lengths of d progressions."""
from math import gcd,isqrt
from pathlib import Path
import runpy,sys
lib=runpy.run_path(str(Path(__file__).with_name('lift-fast.py')))
gate,sf,threshold=map(lib.get,('gate','sf','threshold'))
def count(b,factor):
    H=(2**(109-b%2-10*(b%3==0)-(b>=16)-(b>=16384))-1)//b**3+1
    T=threshold(H)*factor
    C=isqrt(H//(T+1)**3)
    L=isqrt(((2**98-1)//b**3+1)//(T+1)**3)
    g=gcd(b**3,9)
    m=b**3//g
    k,p,q=gate(b)
    raw=0
    cost=0
    for r in range(b):
        if gcd(r,b)!=1:continue
        x=r**3%b
        for j in {(p>>(5*(x%18)))%32,(q>>(5*(x%18)))%32}:
            c=x+b*j
            if c<=C:
                num=(C-c)//(k*b)+1
                raw+=num
                cost+=((H/c**2)**(1/3)+3*H**(1/3)*(C**(1/3)-c**(1/3))/(k*b))/m
        if b%3 and x<=L:
            raw+=(L-x)//b+1
            cost+=((H/x**2)**(1/3)+3*H**(1/3)*(L**(1/3)-x**(1/3))/b)/m
    return (T//((8 if b%2==0 else 4)*(1 if b%3 else 3)),raw,round(cost))
if __name__=='__main__':
    print('b,step rows,tail c,approx tail d incl extra steps')
    for b in range(2,64):
        if sf(b):print(b,*count(b,1))
    for lo in [64,128,256,512,1024]:
        print('interval',lo,2*lo)
        for factor in (1,2):
            print(factor,*map(sum,zip(*(count(b,factor)for b in range(lo,2*lo) if sf(b)))))
