"""Count candidate rows and detect special Pell solutions, without emitting Lean."""
from sieve_heads import parameters,pack,squarefree_factors,height,cut
from collections import Counter
import argparse,sys

def trial(lo,hi):
    Tally=Counter()
    max_r=max_s=0
    for b in range(lo,hi):
        ps=squarefree_factors(b)
        if not ps:continue
        k,step,_,P,B=parameters(b,127)
        T=24*(cut(height(b)-1,5)//24+1)
        stats=Counter()
        size=T//step
        for start in range(0,size,256):
            pack(b,step,P,B,start,min(256,size-start),stats)
        max_r=max(max_r,stats.pop('rbits'))
        max_s=max(max_s,stats.pop('sbits'))
        print('b',b,'T',T,dict(stats),flush=True)
        Tally.update(stats)
    print('total',lo,hi,dict(Tally),'bits',max_r,max_s,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('lo',type=int)
    p.add_argument('hi',type=int)
    a=p.parse_args()
    trial(a.lo,a.hi)
