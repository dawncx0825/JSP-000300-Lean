"""Produce Lucas primality proof terms, using tentative factors for small cases."""
from math import gcd
from functools import lru_cache
from collections import Counter

def probable(n):
    if n<2:return False
    d=n-1
    while not d%2:d//=2
    for a in [2,3,5,7,11,13,17,19,23,29,31,37,41]:
        if a>=n:break
        t=d
        x=pow(a,d,n)
        if x==1:continue
        while t<n-1 and x!=n-1:
            x=x*x%n
            t*=2
        if t==n-1:return False
    return True

@lru_cache(None)
def factors(n):
    if n==1:return []
    if probable(n):return [n]
    for p in range(2,2000):
        if n%p==0:return [p]+factors(n//p)
    for k in range(1,10):
        x=y=2
        for _ in range(500000):
            x=(x*x+k)%n
            y=(y*y+k)%n
            y=(y*y+k)%n
            p=gcd(x-y,n)
            if p!=1:break
        if 1<p<n:return sorted(factors(p)+factors(n//p))
    raise ValueError(n)

def witness(n):
    # Prefer direct divisors of exponent 1 to full factorization.
    for k in range(2,10000):
        if n%k==0 and n%(k*k) and probable(k):return k
    return min(p for p,k in Counter(factors(n)).items() if k==1)

def generate(ps):
    done=set()
    def add(p):
        if p in done:return
        done.add(p)
        if p<10000:
            print(f'private theorem prime{p} : Nat.Prime {p} := by decide +kernel')
            return
        qs=factors(p-1)
        for q in qs:add(q)
        a=next(a for a in range(2,p) if all(pow(a,(p-1)//q,p)!=1 for q in qs))
        pf='True.intro'
        for q in reversed(qs):pf=f'⟨prime{q},{pf}⟩'
        print(f'private theorem prime{p} : Nat.Prime {p} :=\n  Lucas.certify {p} {a} {p.bit_length()} {qs} {pf} (by decide +kernel)')
    for p in sorted(ps):add(p)
