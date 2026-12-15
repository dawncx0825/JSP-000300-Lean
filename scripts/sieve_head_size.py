"""Progression counts and local-density estimates, with no row search."""
from math import isqrt,prod
from sieve_approx_band import height
from long_example import cut

def squarefree_factors(n):
    ps=[]
    i=2
    while i*i<=n:
        if n%i==0:
            n//=i
            if n%i==0:return None
            ps.append(i)
        i+=1
    if n>1:ps.append(n)
    return ps

def estimate(lo,hi):
    primes=[p for p in range(3,128) if all(p%q for q in range(2,isqrt(p)+1))]
    count=rows=masks=0
    density=0.
    for b in range(lo,hi):
        ps=squarefree_factors(b)
        if ps is None:continue
        count+=1
        T=cut(height(b),5)
        step=(4 if b%2 else 8)*(1 if b%3 else 3)
        m=(T+step-1)//step
        rows+=m
        masks+=b
        qr=prod((p-1)/(2*p) for p in ps if p>3)
        rough=prod((p-1)/p for p in primes if b%p and pow(-b,(p-1)//2,p)!=1)
        density+=qr*rough*m
    print(lo,hi,'b',count,'raw',rows,'model',round(density),'mask work',masks)
if __name__=='__main__':
    for lo,hi in zip((2,64,256,1024,4096,16384),(64,256,1024,4096,16384,32768)):
        estimate(lo,hi)
