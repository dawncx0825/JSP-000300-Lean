"""Performance model for the square branch. This is not a certificate generator."""
from functools import lru_cache
from math import gcd,isqrt
from random import Random
from sieve_partition import tailcuts,endlane
from sieve_small import gap

@lru_cache(None)
def divisors(n):
    m=n
    ps=[]
    for p in range(3,isqrt(n)+1,2):
        if m%p==0:
            m//=p
            if m%p==0:return None
            ps.append(p)
    if m>1:ps.append(m)
    return ps

def work(v,z):
    dv,dz=divisors(v),divisors(z)
    if dv is None or dz is None or gcd(v,z)!=1:return 0,0
    if not all(pow(2*z,(p-1)//2,p)==1 for p in dv):return 0,0
    if not all(pow(-2*v,(p-1)//2,p)==1 for p in dz):return 0,0
    return 1,gap(v,z)[0]

def sample(T,n=8192):
    rnd=Random(127)
    count=steps=0
    for _ in range(n):
        v=2*rnd.randrange(T//2)+1
        z=8*rnd.randrange(T//8)+(v+2)%8
        c,k=work(v,z)
        count+=c;steps+=k
    factor=T*T/16/n
    return round(count*factor),round(steps*factor)

def pilot(T=2048,W=16):
    for b,i in [(1,0),(7,T//8-W)]:
        left=[8*j+b for j in range(i,i+W)]
        right=[8*j+(b+2)%8 for j in range(i,i+W)]
        count=steps=0
        for v in left:
            for z in right:
                c,k=work(v,z)
                count+=c;steps+=k
        print('tile',left[0],right[0],'pairs',count,'steps',steps,
              'mask entries',[sum(s for s in L if divisors(s)!=None) for L in [left,right]])

def data(T):
    pairs,steps=sample(T)
    rows=tailcuts(T,14000)
    valid=sum(v for v in range(1,T,2) if divisors(v)!=None)
    return (T,valid,T*T//16,pairs,steps,endlane(T),sum(c for _,_,c in rows))
if __name__=='__main__':
    pilot()
    print('T mask_checks pairs passed_est steps_est lanes tail_tests')
    for T in range(1024,3329,256):print(*data(T))
