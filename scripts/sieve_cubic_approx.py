"""Numerical trial of determinant certificates on individual cubic sectors."""
from math import gcd,isqrt
from random import Random
from collections import Counter
from long_example import cut
from sieve_cubic import cube_gate
from sieve_approx import height

def val(f,r,s):
    a,b,c,d=f
    return a*r**3+3*b*r*r*s+3*c*r*s*s+d*s**3

def proof(f,r,s,Mx,My,lo):
    a,b,c,d=f
    assert a>0>d and (b>=0 or c<=0) and r>0 and s>0 and gcd(r,s)==1
    e=abs(val(f,r,s))
    if e==1:return None
    if b>=0 and r<=-d and e*My<=a*r*r+3*b*r*s:return 'right'
    if c<=0 and s<=a and e*Mx<=-d*s*s-3*c*r*s:return 'left'
    if b>=0 and s<=a and e*Mx*My<(a*r*r+3*b*r*s)*Mx-d*s*s*My:return 'rightplus'
    if c<=0 and r<=-d and e*Mx*My<(-d*s*s-3*c*r*s)*My+a*r*r*Mx:return 'leftplus'
    if min(a*r*s,-d*s*s)*lo > r*s*s and b>=0 and e*My<=a*r*r+3*b*r*s:return 'rightnorm'
    if min(-d*s*r,a*r*r)*lo > s*r*r and c<=0 and e*Mx<=-d*s*s-3*c*r*s:return 'leftnorm'
    if b>0 and c>0:
        if -d*My<3*c or -d*My*e<=3*c*(-d-r)*s*s:return 'rightedge'
    if b<0 and c<0:
        if a*Mx< -3*b or a*Mx*e<=-3*b*(a-s)*r*r:return 'leftedge'
    return None

def cert(f,X,Y,lo):
    if min(f)>=0 or max(f)<=0:return 'uniform'
    if f[0]<0:f=tuple(-x for x in f)
    a,b,c,d=f
    assert a>0>d and (b>=0 or c<=0)
    U,V=(0,1),(1,0)
    for _ in range(60):
        r=U[0]+V[0];s=U[1]+V[1]
        t=proof(f,r,s,X,Y,lo)
        if t:return t
        if r>-d*lo and s>a*lo:return 'retry'
        sg=1 if val(f,r,s)>0 else -1
        A,B=(V,U) if sg==1 else (U,V)
        def nxt(i):return A[0]+i*B[0],A[1]+i*B[1]
        L,R=1,2
        while sg*val(f,*nxt(R))>0:R*=2
        while L+1<R:
            m=(L+R)//2
            if sg*val(f,*nxt(m))>0:L=m
            else:R=m
        if L>1:
            t=proof(f,*nxt(L),X,Y,lo)
            if t:return t
        if sg==1:V=nxt(L)
        else:U=nxt(L)
    return 'fail'

def trial(b,D,N):
    B=height(b)
    C=isqrt(B//(D+1)**3)
    def prod(v,w):return (v[0]*w[0]-b*v[1]*w[1],v[0]*w[1]+v[1]*w[0])
    def norm(v):return v[0]**2+b*v[1]**2
    rays=[(1,0),(1,1),(0,1),(-1,1),(-1,0)]
    rng=Random(61)
    stats=Counter()
    n=hits=0
    while n<N:
        x=rng.randrange(1,1+isqrt(C));y=rng.randrange(1,1+isqrt(C//b))
        c=x*x+b*y*y
        if c>C or gcd(x,y)!=1 or gcd(c,2*b)!=1 or b==3 and c%9!=1 or not cube_gate(x,c,c):continue
        n+=1
        t=(x,y)
        t2=prod(t,t)
        limit=cut(B//(c*c),3)
        ok=True
        for l,r in zip(rays,rays[1:]):
            f=tuple(prod(prod(t2,prod(u,v)),w)[0] for u,v,w in ((l,l,l),(l,l,r),(l,r,r),(r,r,r)))
            tag=cert(f,isqrt(limit//norm(l)),isqrt(limit//norm(r)),D//(2*(b+1)))
            stats[tag]+=1
            if tag in ('retry','fail'):ok=False
        hits+=int(ok)
    print('b',b,'D',D,'complete sectors per vector',hits,'/',N,'sectors',dict(stats))
if __name__=='__main__':
    trial(2,2**24,1024)
    trial(3,2**20,1024)
