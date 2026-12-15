"""Diagnostic for two fixed rows, with optional coprimality and 2-adic pruning."""
from math import gcd,isqrt
from long_example import cut,visit
from full_form import basis,power
import nonprincipal as ring
from functools import lru_cache
@lru_cache(None)
def item(w,e,a,b,limit):
    d=5-e
    rays=basis(a,-103 if d==2 else 103,d)
    count=depth=0
    hits=[]
    for l,r in zip(rays,rays[1:]):
        q=[ring.dot(y,z)//a**d for y,z in [(l,l),(l,r),(r,r)]]
        f=[ring.prod(power(w,d),ring.prod(power(l,e-h),power(r,h)))[0]//a**6 for h in range(e+1)]
        if abs(f[0])==1 and q[0]<=limit:hits.append(q[0])
        dep,n,hits0=visit(q,f,limit)
        count+=n
        depth=max(depth,dep)
        hits.extend(hits0)
    return count,depth,hits
def trial(c,ct=None,gate=True):
    a,x=207,103
    b=ring.b=a*c-x*x
    B=(2**(112-b%2)-1)//b**3+1
    H=cut(B,5)
    ct=ct or H
    dt=cut(B//(ct+1)**2,3) if gate else H
    count=depth=0
    hits=[]
    sizes=[]
    for e,M in ((3,ct),(2,dt)):
        rays=basis(a,x if e==3 else -x,e)
        total=short=0
        for u,v in zip(rays,rays[1:]):
            for j in range(1,1+isqrt(M*a**e//ring.dot(u,u))):
                for k in range(1+isqrt(M*a**e//ring.dot(v,v))):
                    if gcd(j,k)!=1:continue
                    w=ring.add(ring.add((0,0),u,j),v,k)
                    m=ring.dot(w,w)//a**e
                    if m>M:continue
                    total+=1
                    if gate and (gcd(b,m)!=1 or m%(2 if e==3 else 4 if b%2 else 8)!=1):continue
                    short+=1
                    n,dep,hs=item(w,e,a,b,cut(B//m**(5-e),e))
                    count+=n
                    depth=max(depth,dep)
                    hits.extend((e,m,i) for i in hs)
        sizes.append((total,short))
    return count,depth,ct,dt,sizes,hits
for c in (208,209):
    base=trial(c,gate=False)
    print('c',c,'base',base,'gated',trial(c))
    print('best',min(trial(c,t) for t in range(1000,16001,100)))
