"""Generator for the kernel-checked binary cubic sectors, using integer arithmetic only."""
from math import isqrt, gcd
from pathlib import Path
from collections import Counter
from long_example import cut, split
from three_tail import DEFAULTS, vectors
import sys

W=1<<32
FUEL=96

def val(f,r,s):
    a,b,c,d=f
    return ((a*r+3*b*s)*r+3*c*s*s)*r+d*s**3

def cert(q,f,T,M):
    if f[0]<0:f=[-x for x in f]
    a,b,c,d=f
    if not (a>0>d and (b>=0 or c<=0)):return
    X,Y,N=isqrt(M//q[0]),isqrt(M//q[2]),T//(max(q[0],q[2])+q[1])+1
    def hit(r,s):
        if max(r,s)>=W:return
        e=abs(val(f,r,s))
        if e==1:return
        def test(a,b,c,d,x,y,r,s):
            if b<0:return False
            p=a*r*r+3*b*r*s
            return (r<=d and e*y<=p or s<=a and e*x*y<p*x+d*s*s*y
                    or r*s*s<min(a*r*s,d*s*s)*N and e*y<=p
                    or b>0 and c>0 and (d*y<3*c or d*y*e<=3*c*(d-r)*s*s))
        if test(a,b,c,-d,X,Y,r,s):return 1+4*(r+W*s)
        if test(-d,-c,-b,a,Y,X,s,r):return 3+4*(s+W*r)
    U,V=(0,1),(1,0)
    for _ in range(48):
        r,s=U[0]+V[0],U[1]+V[1]
        if max(r,s)>=W:return
        t=hit(r,s)
        if t:return t
        h=val(f,r,s)
        if not h:return
        sg=1 if h>0 else -1
        A,B=(V,U) if sg==1 else (U,V)
        def nxt(i):return A[0]+i*B[0],A[1]+i*B[1]
        L,R=1,2
        while R<W and sg*val(f,*nxt(R))>0:R*=2
        while L+1<R:
            m=(L+R)//2
            if sg*val(f,*nxt(m))>0:L=m
            else:R=m
        if L>1:
            t=hit(*nxt(L))
            if t:return t
        if sg==1:V=nxt(L)
        else:U=nxt(L)

def encode(b,T,H,c,x,y,stats):
    M=cut(H//(c*c),3)
    a,m=x*x-b*y*y,-2*b*x*y
    result=[]
    for sign in (1,-1):
        stack=[([1,0,b],[a*sign,m,-b*a*sign,-b*m],1)]
        while stack:
            q,f,l=stack.pop()
            stats['depth']=max(l,stats['depth'])
            assert l<=FUEL,(b,c,x,y,q,f,l)
            mid=q[0]+2*q[1]+q[2]
            v=val(f,1,1)
            if mid>M or ((min(f)>=0 or max(f)<=0) and abs(v)>=2):continue
            t=cert(q,f,T,M)
            if t:
                stats['fraction']+=1
                result.append((t,4*W*W))
                continue
            assert mid<=T or abs(v)!=1,(b,c,x,y,q,f,mid,v)
            stats['split']+=1
            result.append((0,2))
            left,right=split(q);fl,fr=split(f)
            stack.extend([(right,fr,l+1),(left,fl,l+1)])
    return result

def row(b,T,H,y,stats):
    result=[]
    for c,x,y in vectors(b,T,H,y,1):
        stats['vectors']+=1
        result+=encode(b,T,H,c,x,y,stats)
    w=0
    for v,k in reversed(result):w=w*k+v
    return w

if __name__=='__main__':
    b=int(sys.argv[1])
    T,H=DEFAULTS[b]
    start=int(sys.argv[2]) if len(sys.argv)>2 else 1
    n=int(sys.argv[3]) if len(sys.argv)>3 else 1+isqrt(isqrt(H//(T+1)**3)//b)-start
    stats=Counter()
    data=[]
    for y in range(start,start+n):
        data.append(row(b,T,H,y,stats))
    print(b,T,H,start,n,stats,'maxbits',max(data).bit_length())
