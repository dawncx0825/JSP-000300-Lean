"""Small exact test of a joint Farey search. Diagnostics only, no trust in this code."""
from math import gcd,isqrt
from collections import Counter
from long_example import cut
from functools import lru_cache
from time import process_time

def compare(b,B,sym=False):
    def mul(p,q):
        return p[0]*q[0]-b*p[1]*q[1],p[0]*q[1]+p[1]*q[0]
    def dot(p,q):
        return p[0]*q[0]+b*p[1]*q[1]
    def re(p,q):
        return p[0]*q[0]-b*p[1]*q[1]
    def norm(p):return dot(p,p)
    def ray(u,v):return (u[0]+v[0],u[1]+v[1])
    x,y,z,w=(1,0),(0,1),(-1,0),(1,1)
    S=[(x,), (x,y), (y,), (y,z)]
    T=([(x,), (x,w),(w,)] if b==1 else S[:3]) if sym else S
    @lru_cache(2048)
    def info(c,e):
        u=c[0]
        v=c[-1]
        m=u if len(c)==1 else ray(u,v)
        val=norm(m)
        mix=[mul(u,u)] if len(c)==1 else [mul(u,u),mul(u,v),mul(v,v)]
        if e==3:mix=[mul(h,u) for h in mix]+([] if len(c)==1 else [mul(mix[-1],v)])
        children=() if len(c)==1 else [(u,m),(m,),(m,v)]
        if len(c)==1:
            if e==2:bad=(val%2!=1 or gcd(val,b)>1)
            else:bad=(val%(8 if b%2==0 else 4)!=1 or gcd(val,b)>1)
        else:bad=False
        return bad,val,mix,norm(u)*norm(v),children
    def descend(roots):
        stats=Counter()
        centers=Counter()
        stack=list(roots)
        while stack:
            t,s=stack.pop()
            stats['nodes']+=1
            bt,vt,mt,wt,ct=info(t,2)
            bs,vs,ms,ws,cs=info(s,3)
            if bt or bs or vt**2*vs**3>B:continue
            stats['within']+=1
            if not ct and not cs:
                if abs(re(mt[0],ms[0]))==1:centers[vt**2*vs**3-1]+=1
                continue
            products=[re(a,c) for a in mt for c in ms]
            if min(products)>=0 or max(products)<=0:
                # The diagonal is the lower bound on the absolute value.
                # If it is 1 retain the box. The unweighted sum suffices here.
                if abs(sum(products))!=1:continue
            if ct and cs:
                stats['mixed']+=1
            else:stats['single']+=1
            if ct and (not cs or 4*ws>=9*wt):stack.extend((c,s) for c in ct)
            else:stack.extend((t,c) for c in cs)
        return stats,centers
    h=cut(B,5)
    def shorts(e):
        for i in range(isqrt(h)+1):
            for j in range(-isqrt(h),isqrt(h)+1):
                if i==0 and j<=0 or gcd(i,j)!=1:continue
                if sym and e==2 and (j<0 or b==1 and i<j):continue
                p=((i,j),)
                bad,v,*_=info(p,e)
                if not bad and v<=h:yield p
    def baseline():
        for t in shorts(2):
            for s in S:yield t,s
        for s in shorts(3):
            for t in T:yield t,s
    old,old_hits=descend(baseline())
    new,new_hits=descend(((t,s) for t in T for s in S))
    assert set(old_hits)==set(new_hits),(old_hits,new_hits)
    return h,old,new,len(new_hits)
if __name__=='__main__':
    for b in (1,2,3):
        for k in (20,27,34,41,46):
            h,old,new,hits=compare(b,2**k,True)
            print(b,k,h,old['nodes'],new['nodes'],new['mixed'],new['single'],hits,round(old['nodes']/new['nodes'],2))
