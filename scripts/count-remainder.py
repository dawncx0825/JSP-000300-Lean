"""Exact interval bookkeeping independent of every Lean proof."""
from math import isqrt
from pathlib import Path
import argparse,hashlib
p=argparse.ArgumentParser()
p.add_argument('intervals',nargs='+',type=lambda s:tuple(map(int,s.split('-'))))
args=p.parse_args()
last=1
total=0
for l,u in args.intervals:
    assert last<=l<u
    last=u
    vals=[b for b in range(l,u) if all(b%(k*k) for k in range(2,isqrt(b)+1))]
    # Independent square-marking check.
    bad=set()
    for j in range(2,isqrt(u-1)+1):
        m=j*j
        bad.update(range((-l)%m+l,u,m))
    assert set(vals)==set(range(l,u))-bad
    payload=''.join(str(b)+'\n' for b in vals)
    print(l,u,len(vals),hashlib.sha256(payload.encode()).hexdigest())
    total+=len(vals)
print('total',total)
