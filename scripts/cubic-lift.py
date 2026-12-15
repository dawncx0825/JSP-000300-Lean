"""Explore the exact lift identity. All numerical results are diagnostics."""
from math import gcd,isqrt
import argparse

def sf(b):
    i=2
    while i*i<=b:
        if not b%(i*i):return False
        i+=1
    return True

def limit(b):
    e=109-b%2-10*(b%3==0)-(b>=16)-(b>=16384)
    return (2**e-1)//b**3+1

def icbrt(n):
    if n<=1:return n
    x=1<<((n.bit_length()+2)//3)
    while True:
        y=(2*x+n//(x*x))//3
        if y>=x:return x
        x=y

def lift(b,T):
    H=limit(b)
    C=isqrt(H//(T+1)**3)
    g=gcd(b**3,9)
    m=b**3//g
    tests=ct=hits=0
    for r in range(b):
        if gcd(r,b)!=1:continue
        u=pow((9//g)*r**8,-1,m)
        R=r**3
        for c in range(R%b,C+1,b):
            if c%2==0:continue
            if c%9 not in ([1,8] if not b%3 else [1,8,4,5] if b%3==1 else range(9)):continue
            ct+=1
            d0=u*(20*R**2+5*c*c-16*R*c)%b**3//g
            d=d0+((T-d0)//m+1)*m
            if d**3*c*c>H:continue
            for j in range(d,icbrt(H//(c*c))+1,m):
                if j%(4 if b%2 else 8)!=1:continue
                tests+=1
                n=c*c*j**3-1
                assert n%b**3==0
                a=isqrt(n//b**3)
                if a*a*b**3==n and n%4==0 and (a*b%3==0 or a%9 in (1,8)):
                    print('hit',b,n,a,c,j)
                    hits+=1
    print('b,T,max c,checked c,checked d,hits',b,T,C,ct,tests,hits)

def costs():
    for lo in (16,32,64,128,256,512,1024,2048,4096,8192):
        for w in (1,2,4):
            n=R=C=D=tail=0
            for b in range(lo,2*lo):
                if not sf(b):continue
                n+=1
                H=limit(b)
                T=int(round(H**.2))*w
                cmax=isqrt(H//(T+1)**3)
                g=gcd(b**3,9)
                m=b**3//g
                R+=b
                C+=cmax
                D+=T
                tail+=3*H**(1/3)*cmax**(1/3)/m
            print(lo,w,n,R,C,D,round(tail))

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('case',type=int,nargs='*')
    args=parser.parse_args()
    if args.case: lift(*args.case)
    else: costs()
