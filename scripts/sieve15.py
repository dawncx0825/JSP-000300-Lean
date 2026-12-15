"""Exact preflight against the proposed six next bands, by residue classes."""
from math import gcd
from sieve16 import Q, G, reject

bands = [
    (32768,36864,972,1458,432,48),
    (36864,41472,648,1024,324,32),
    (41472,49152,486,729,216,24),
    (49152,55296,288,432,128,12),
    (55296,62208,192,288,96,9),
    (62208,65536,128,216,64,6)]

def rows():
    for lo,hi,two,odd,other,act in bands:
        for a in range(2,odd):
            for r in range(12):
                if r%4==0 or (a%2 and r%2):continue
                if a*r%3==0:
                    if a>=act:continue
                elif a%9 not in (1,8) or a>=(odd if a%2 else two if a%4==2 and r%2 else other):continue
                yield a, range(lo+(r-lo)%12,hi,12)

def scan():
    totals=[0]*7
    fails=[]
    for a,bs in rows():
        for b in bs:
            n=a*a*b**3
            M=n*n-1
            g=gcd(M,Q)
            totals[0]+=1
            if n>=2**66:totals[1]+=1
            elif M%(g*g):totals[2]+=1
            elif reject(n-1):totals[3]+=1
            elif reject(n+1):totals[4]+=1
            elif reject(n-1,G):totals[5]+=1
            elif reject(n+1,G):totals[6]+=1
            else:fails.append((a,b))
    print('total high filter left right deep-left deep-right',totals,'exceptions',fails[:50],len(fails))
if __name__=='__main__':scan()
