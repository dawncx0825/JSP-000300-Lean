"""Small-d bounds for the one- or multi-fraction Pell tests."""
from math import gcd,isqrt
from random import Random
from collections import Counter
def height(b):
    j=109-(b%2)-10*(b%3==0)-(b>=16)-(b>=16384)
    return (2**j-1)//(b**3)+1

def fractions(K,L,M):
    D=K*L
    R=isqrt(D)
    if R*R==D:return
    p,q=0,K
    r0,r,s0,s=0,1,1,0
    for i in range(128):
        z=(p+R)//q
        r0,r=r,z*r+r0
        s0,s=s,z*s+s0
        p=z*q-p
        q=(D-p*p)//q
        if r:
            E=L*s*s-K*r*r
            assert E and gcd(r,s)==1
            yield r,s,E
            if s*s>=2*K*r*M:return

def certs(b,d):
    K,L=b**3,d**3
    H=height(b)
    N=isqrt(H//L)
    m=isqrt(K)+1 if d==1 else 1
    fracs=[]
    for r,s,E in fractions(K,L,N):
        fracs.append((r,s,E))
        if 2*K*r*m-s*s-K-1>=abs(E)*m*N:
            break
    out=[]
    while m<=N:
        # Once the end of the row is covered prefer the smallest denominator.
        M,neg_s,r,E=max((min(N,(2*K*r*m-s*s-K-1)//(abs(E)*m)),-s,r,E) for r,s,E in fracs)
        s=-neg_s
        if M<m:return out,m
        out.append((m,M,r,s,E))
        m=M+1
    return out,None

def table(b,k,step):
    rng=Random(800)
    for j in range(0,k,3):
        lo,hi=2**j,2**min(k,j+3)
        i0,i1=(lo+step-2)//step,(hi+step-2)//step
        js=rng.sample(range(i0,i1),min(128,i1-i0))
        if not js:continue
        rows=[]
        for i in js:
            d=1+step*i
            if any(d%(p*p)==0 for p in range(2,isqrt(d)+1)):continue
            cert,bad=certs(b,d)
            rows.append((d,cert,bad))
        fails=[(d,bad) for d,cert,bad in rows if bad]
        hits=[(d,r,s) for d,cert,bad in rows for m,M,r,s,E in cert if E==1 and m<=s<=M]
        print(b,lo,hi,len(rows),dict(Counter(len(c) for d,c,bad in rows)),len(fails),len(hits))
        if fails:print('failed',fails[:3])
        if hits:print('hits',hits[:3])
if __name__=='__main__':
    table(2,20,8)
    table(3,18,12)
