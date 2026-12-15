"""Exact count and optional preflight of the mod-108 grid for 4096 <= b < 8192.

The bounds correspond respectively to the unramified class, the class
3 | n and the rebate class 27 | (n-1)*(n+1). Columns distinguish odd a,
the exact 2-adic exponent 2, and the remaining even cases.
"""
from math import gcd, prod, isqrt
from sieve_range import prime,cube
from sieve16 import Q,G,reject
from sieve13 import rad

powers = (
    ((17,23),(37,10),(1,32)),
    ((42,4),(16,20),(45,1)),
    ((41,2),(34,6),(25,11)),
)
caps=tuple(tuple(2**i*3**j for i,j in row) for row in powers)

def rows(b):
    g=gcd(b,rad)
    if gcd(g,b//g)!=1:return
    for x in range(2,110):
        if x%2 and b%2:continue
        j=0 if x%2 else 1 if x%4==2 and b%2 else 2
        if x*b%3==0:i=1
        elif x%9 not in (1,8):continue
        else:i=2 if x*x*b**3%27 in (1,26) else 0
        yield i,range(x,(caps[i][j]+b**3-1)//b**3,108)

def counts():
    total=[0,0,0]
    for lo in range(4096,8192,256):
        t=[0,0,0]
        for b in range(lo,lo+256):
            for i,r in rows(b):
                t[i]+=len(r)
                total[i]+=len(r)
        print(lo,t,sum(t))
    print('total',total,sum(total))

def scan():
    B=prod(p for p in range(2,12001) if prime(p))
    B3=B**3
    B9=B3**3
    def batch(m):
        if m%gcd(m,B)**2:return True
        for F in (B3,B9):
            r=m//gcd(m,F)
            if 0<r<=12000**5 and gcd(r,B)==1 and isqrt(r)**2!=r and not cube(r):return True
        return False
    totals=[0]*8
    fails=[]
    for b in range(4096,8192):
        for i,row in rows(b):
            for a in row:
                n=a*a*b**3
                M=n*n-1
                g=gcd(M,Q)
                totals[0]+=1
                if M%(g*g):totals[1]+=1
                elif reject(n-1):totals[2]+=1
                elif reject(n+1):totals[3]+=1
                elif reject(n-1,G):totals[4]+=1
                elif reject(n+1,G):totals[5]+=1
                elif batch(n-1 if n%3==1 else n+1):totals[6]+=1
                elif batch(n+1 if n%3==1 else n-1):totals[7]+=1
                else:fails.append((a,b))
        if (b+1)%512==0:print('through',b,totals,'misses',len(fails))
    print('total filter left right deep-left deep-right batch-other batch-second',
          totals,'exceptions',fails[:50],len(fails))

if __name__=='__main__':
    import sys
    counts()
    if '--scan' in sys.argv:scan()
