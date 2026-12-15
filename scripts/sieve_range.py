"""Integer diagnostic for high-b residual branches. No floating-point roots."""
from math import gcd, isqrt, prod

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def cube(n):
    lo,hi=0,n+1
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**3<=n:lo=mid
        else:hi=mid
    return lo**3==n

K=4600
P=prod(p for p in range(2,K+1) if prime(p))
B=P**3

def reject(m):
    d=gcd(m,B)
    r=m//d
    return 0<r<=K**5 and gcd(r,P)==1 and isqrt(r)**2!=r and not cube(r)

if __name__=='__main__':
    print('cover',K,'bits',P.bit_length())
    for a in (10,17,19):
        bins=[0]*3
        remain=[]
        for b in range(2**17,147456):
            if b%3==0 or b%4==0 or (a%2 and b%2):
                continue
            n=a*a*b**3
            bins[0]+=1
            if reject(n-1):
                bins[1]+=1
            elif reject(n+1):
                bins[2]+=1
            else:remain.append(b)
        print('factor',a,'total left right',bins,'uncovered',remain[:25],len(remain))
