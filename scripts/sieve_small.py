"""Exact small tests and cost bounds for the b = 1 square case."""
from math import isqrt,gcd
from collections import Counter
from long_example import cut
def cap(a):
    if a%9 not in (0,1,3,6,8):return 0
    return 1 << (56-(a%4==0)-5*(a%3==0))

def count_tail(T):
    # Count a=u²v³+sign. Keep all v with 2,3-adic squarefree tests only.
    total=Counter()
    for u in range(1,1+isqrt(2**56//(T+1)**3),2):
        for sign in (-1,1):
            for r in range(1,36,2):
                if r%9==0:continue
                a=u*u*r**3+sign
                lim=cap(a)
                if not lim:continue
                vmax=cut((lim-1-sign)//(u*u),3)
                total[sign]+=max(0,(vmax-r)//36-(T-r)//36)
    return total

def gap(v,z,top=2**56):
    # Signed recurrence for z³w² - v³u² = 2.
    if v==z:return 0,[]
    A,C=z**3,v**3
    P=0;pos=True
    x,y=0,1
    if A<C:A,C,x,y,pos=C,A,y,x,False
    R=isqrt(A*C)
    capU=isqrt((top-2)//v**3)
    steps=0;out=[]
    while x+y<=capU:
        assert A+2*P>C and R**2<A*C+P*P<(R+1)**2
        r=(P+R)//C
        P2=C*r-P
        U=A+r*(P-P2)
        assert r>=1 and P2>0 and U>0
        if pos:
            if U==2:out.append(x+r*y)
            if r>1 and A+2*P-C==2:out.append(x+y)
        A,C,P,x,y,pos=C,U,P2,y,x+r*y,not pos
        steps+=1
    return steps,[u*u*v**3+1 for u in out if u<=capU and u%2]
def count_head(T):
    def sf(v):return all(v%(q*q) for q in range(2,isqrt(v)+1))
    ranges={v:{i*i%v for i in range(v)} for v in range(1,T+1,2) if sf(v)}
    n=0;kept=0;steps=0;hits=[]
    for v in ranges:
        for z in ranges:
            if (z-v)%8!=2 or gcd(v,z)!=1:continue
            n+=1
            if (2*z)%v not in ranges[v] or (-2*v)%z not in ranges[z]:continue
            kept+=1
            k,ans=gap(v,z)
            steps+=k
            hits += [(a,v,z) for a in ans]
    print('head',T,'odd sf',len(ranges),'mod8/cop',n,'QR',kept,'steps',steps,'hits',len(hits),sorted(hits)[:12])

if __name__=='__main__':
    for i in (128,256,512):
        count_head(i)
    for i in (1024,2048,4096,8192):
        res=count_tail(i)
        print('tail',i,res,sum(res.values()))
