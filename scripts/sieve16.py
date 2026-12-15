"""Exact diagnostics for the 2^16 ≤ b < 2^17 sieve."""
import math
from sieve_range import prime,cube
from math import gcd,isqrt,prod
K=10000
P=prod(p for p in range(2,K+1) if prime(p))
Q=prod(p for p in range(2,510) if prime(p))
F=P**3
G=P**9
def reject(m,F=F):
    d=gcd(m,F)
    r=m//d
    return 0<r<=K**5 and gcd(r,P)==1 and isqrt(r)**2!=r and not cube(r)
def candidates(a,b):
    if b%4==0 or (a%2 and b%2):return False
    if a*b%3==0:
        return a<6 and b<82944
    if a%9 not in (1,8):return False
    t2,t3,to=(
        (108,192,54) if b<73728 else
        (81,128,36) if b<82944 else
        (54,96,27) if b<98304 else
        (32,54,16) if b<110592 else
        (24,36,12) if b<124416 else
        (16,24,8))
    return a<(t3 if a%2 else t2 if a%4==2 and b%2 else to)
def scan():
    print('primes',K,'bits',P.bit_length(),'small filter bits',Q.bit_length())
    totals=[0]*6
    fails=[]
    for a in range(2,192):
        for b in range(65536,131072):
            if not candidates(a,b):continue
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
    print('total filter left right',totals,'exceptions',fails[:50],len(fails))
if __name__=='__main__':
    scan()
