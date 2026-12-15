"""Integer preflight for 8192 <= b < 16384. Lean checks every survivor."""
from math import gcd, prod
from sieve_range import prime
from sieve16 import Q,G,reject

rad=prod(p for p in range(2,128) if prime(p))

def bound(x,b):
    if x%2 and b%2:return 0
    cat=0 if x%2 else 1 if x%4==2 and b%2 else 2
    if x*b%3==0:
        return (366028679279376,237494511599616,108452942008704)[cat]
    if x%9 not in (1,8):return 0
    return (12824703626379264,8226356490141696,3799912185593856)[cat]

def rows(b):
    g=gcd(b,rad)
    if gcd(g,b//g)!=1:return
    for x in range(2,38):
        B=bound(x,b)
        if B:yield range(x,(B+b**3-1)//b**3,36)

def scan():
    totals=[0]*6
    fails=[]
    for b in range(8192,16384):
        for row in rows(b):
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
                else:fails.append((a,b))
    print('total filter left right deep-left deep-right',totals,'exceptions',fails[:50],len(fails))

if __name__=='__main__':
    import sys
    print('squarefree test product',rad)
    print('candidate counts for 512-value blocks',
          [sum(len(r) for b in range(i,i+512) for r in rows(b)) for i in range(8192,16384,512)])
    if '--scan' in sys.argv:scan()
