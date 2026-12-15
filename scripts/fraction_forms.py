"""Enumerate reduced primitive forms and their two ideal bases by exact lattice arithmetic."""
from math import gcd,isqrt
from functools import lru_cache
import nonprincipal as ring
from fraction import cert,val,W,FUEL,cut,split
from full_form import power
from collections import Counter
from pathlib import Path
import runpy,sys
from three_tight import limit
lib=runpy.run_path(str(Path(__file__).with_name('lift-fast.py')))

def forms(b):
    for a in range(1,isqrt(4*b//3)+1):
        for x in range(a//2+1):
            r=b+x*x
            if r%a==0 and a*a<=r and gcd(gcd(a,2*x),r//a)==1:
                yield a,x,r//a

@lru_cache(None)
def basis(b,a,x,e):
    ring.b=b
    def good(u):
        for i in range(1,e+1):
            u=ring.prod(u,(x,-1))
            if u[0]%a**i or u[1]%a**i:return False
        return True
    if e==3 and (x==0 or 2*x==a):
        u,v=(a*a,0),(-a*x,a)
        assert good(u) and good(v)
        return [u,ring.add(u,v),v,(-u[0],-u[1])]
    m=a**e
    for y in range(1,m+1):
        if m%y:continue
        u=(m//y,0)
        if not good(u):continue
        for z in range(m//y):
            if good((z,y)):
                u,v=ring.reduce_pair(u,(z,y))
                assert good(u) and good(v)
                assert abs(u[0]*v[1]-u[1]*v[0])==m
                return [u,ring.add(u,v),v,(-u[0],-u[1])]
    raise ValueError((b,a,x,e))

def bounds(b):
    H=(2**(109-b%2-10*(b%3==0)-(b>=16))-1)//b**3+1
    T=lib['threshold'](H)
    H=limit(b)
    C=isqrt(H//(T+1)**3)
    L=isqrt(((2**98-1)//b**3+1)//(T+1)**3)
    return T,H,C,L

def accept(b,c,L):
    return gcd(c,2*b)==1 and (b%3 and c<=L or c%9 in ((1,8),(4,5),(3,6))[b%3])

def chart(a,e,u,v):
    return [ring.dot(i,j)//a**e for i,j in ((u,u),(u,v),(v,v))]

def enumerate_t(b,a,x,h,start=1,n=None):
    ring.b=b
    T,H,C,L=bounds(b)
    u,v=basis(b,a,x,3)[h:h+2]
    p,q,r=chart(a,3,u,v)
    stop=1+isqrt(C//p)
    if n is not None:stop=min(stop,start+n)
    for j in range(start,stop):
        for k in range(isqrt((C-p*j*j)//r)+1):
            c=p*j*j+2*q*j*k+r*k*k
            if c>C:break
            if accept(b,c,L) and gcd(j,k)==1:
                yield j,k,c,ring.add(ring.add((0,0),u,j),v,k)

def sectors(b,a,x,t,c,stats):
    ring.b=b
    T,H,_,_=bounds(b)
    M=cut(H//(c*c),3)
    rays=basis(b,a,-x,2)
    result=[]
    for u,v in zip(rays,rays[1:]):
        q=chart(a,2,u,v)
        assert q[0]<=T and min(q)>=0
        f=[ring.prod(ring.prod(t,t),ring.prod(power(u,3-i),power(v,i)))[0]//a**6 for i in range(4)]
        stack=[(q,f,1)]
        while stack:
            q,f,l=stack.pop()
            stats['depth']=max(l,stats['depth'])
            assert l<=FUEL,(b,a,x,c,t,q,f,l)
            mid=q[0]+2*q[1]+q[2]
            z=val(f,1,1)
            if mid>M or ((min(f)>=0 or max(f)<=0) and abs(z)>=2):continue
            hit=cert(q,f,T,M)
            if hit:
                stats['fraction']+=1
                result.append((hit,4*W*W))
                continue
            assert mid<=T or abs(z)!=1,(b,a,x,c,t,q,f,mid,z)
            stats['split']+=1
            result.append((0,2))
            left,right=split(q);fl,fr=split(f)
            stack.extend([(right,fr,l+1),(left,fl,l+1)])
    return result

if __name__=='__main__':
    for b in range(int(sys.argv[1]),int(sys.argv[2])):
        if not lib['sf'](b):continue
        stats=Counter()
        for a,x,C in forms(b):
            for h in range(3):
                for i,(j,k,c,t) in enumerate(enumerate_t(b,a,x,h)):
                    stats['vectors']+=1
                    if i<int(sys.argv[3]):sectors(b,a,x,t,c,stats)
        print(b,len(list(forms(b))),stats,flush=True)
