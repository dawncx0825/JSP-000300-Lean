"""Exact progression sizes with the 24-grid threshold and density-only projections."""
from math import isqrt,prod
from sieve_head_size import squarefree_factors
from sieve_approx_band import height
from long_example import cut
def model(lo,hi):
    small=[p for p in range(3,128) if all(p%q for q in range(2,isqrt(p)+1))]
    count=rows=0
    density=0.
    for b in range(lo,hi):
        ps=squarefree_factors(b)
        if ps is None:continue
        count+=1
        T=24*(1+cut(height(b)-1,5)//24)
        step=(4 if b%2 else 8)*(1 if b%3 else 3)
        m=T//step
        rows+=m
        qr=prod((p-1)/(2*p) for p in ps if p>3)
        rough=prod((p-1)/p for p in small if b%p and pow(-b,(p-1)//2,p)!=1)
        density+=qr*rough*m
    print(lo,hi,'b',count,'rows',rows,'survivor model',round(density),
          'CPU hrs',round(rows*157.57/259940/3600,2),
          'wall hrs',round(rows*257.03/259940/3600,2))
if __name__=='__main__':
    for lo,hi in ((300,400),(400,1024),(1024,2048),(2048,4096),(300,4096)):
        model(lo,hi)
