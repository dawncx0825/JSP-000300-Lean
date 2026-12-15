"""Audit the perfect-cube branch independently, and propose a short witness list."""
from math import isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def obstruction(b):
    for p in range(2, 30000):
        if any(x % p == 0 and x % (p*p) for x in (b**3-1,b**3+1)) and prime(p):
            return p
    raise ValueError(b)

bound = 2**19
counts = {}
for plus in (True,False):
    count = 0
    for v in range(1,81):
        for u in range(1, isqrt((bound+1) // v**3)+1):
            b = u*u*v**3 + (-1 if plus else 1)
            if b%4 != 2 or ((b+1)%3 != 0) != plus:
                continue
            p = obstruction(b)
            counts[p] = counts.get(p,0) + 1
            count += 1
    print('plus' if plus else 'minus', count)
print('Witnesses', sorted(counts.items()))
print('Lean', sorted(counts, key=lambda n: (-counts[n], n)))
