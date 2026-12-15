"""Sample the short-t side of principal lattices at the full conditional heights."""
from math import gcd,isqrt
from random import Random
from long_example import cut,visit

def cube_gate(x,c,top):
    p=2
    while p*p<=c:
        if c%p==0:
            if p<=top and p%3==1 and pow(4*x,(p-1)//3,p)!=1:return False
            while c%p==0:c//=p
        p+=1
    return c>top or c%3!=1 or c==1 or pow(4*x,(c-1)//3,c)==1

def fn(f,r):
    a,b,c,d=f
    return a+3*b*r+3*c*r*r+d*r**3

def jump(q,f,r):
    a,b,c,d=f
    A,B,C=q
    return (A+2*B*r+C*r*r,B+C*r,C),(fn(f,r),b+2*c*r+d*r*r,c+d*r,d)

def fast(q,f,limit):
    steps=mediants=0
    hits=[]
    if min(f)>=0 or max(f)<=0:
        assert abs(fn(f,1))>=2
        return 0,0,[]
    assert f[0]*f[-1]<0
    if f[0]<0:f=tuple(-x for x in f)
    while q[0]+2*q[1]+q[2]<=limit:
        a,b,c,d=f
        assert a>0>d and (b>=0 or c<=0)
        h=fn(f,1)
        if h==0:
            steps+=1;mediants+=1
            break
        if h<0:
            q=q[::-1];f=tuple(-x for x in f[::-1])
            a,b,c,d=f
        assert fn(f,1)>0
        r=max(1,3*c//(-d)) if b>=0 else 1
        assert fn(f,r)>0
        if q[0]+2*q[1]*r+q[2]*r*r>limit:
            # Count the exact number of ordinary nonterminal mediants.
            k=(isqrt(q[1]**2+(limit-q[0])*q[2])-q[1])//q[2]
            assert 1<=k<r
            mediants+=k
            steps+=1
            break
        steps+=1;mediants+=r
        q,f=jump(q,f,r)
        if abs(f[0])==1:hits.append(q[0])
        assert steps<1000
    return steps,mediants,hits

def cases(b,x,y,limit,compare):
    def prod(v,w):return (v[0]*w[0]-b*v[1]*w[1],v[0]*w[1]+v[1]*w[0])
    t=(x,y);t2=prod(t,t)
    rays=[(1,0),(1,1),(0,1),(-1,1),(-1,0)]
    steps=med=0
    for l,r in zip(rays,rays[1:]):
        q=tuple(v[0]*w[0]+b*v[1]*w[1] for v,w in ((l,l),(l,r),(r,r)))
        f=tuple(prod(prod(t2,prod(u,v)),w)[0] for u,v,w in ((l,l,l),(l,l,r),(l,r,r),(r,r,r)))
        k,h,hits=fast(q,f,limit)
        if compare and h<500:
            _,nodes,original=visit(q,f,limit)
            assert nodes==1+2*h and sorted(hits)==original,(b,t,l,r,q,f,k,h,hits,nodes,original)
        steps+=k;med+=h
    return steps,med

def size(b,H):
    # Count primitive vectors exactly by inclusion-exclusion on the gcd.
    def mu(i):
        p=2
        sign=1
        while p*p<=i:
            if i%p==0:
                i//=p;sign=-sign
                if i%p==0:return 0
            p+=1
        return sign if i==1 else -sign
    n=0
    for g in range(1,1+isqrt(H//(b+1))):
        k=mu(g)
        if not k or gcd(g,2*b)>1:continue
        for y in range(1,1+isqrt(H//(g*g*b))):
            M=isqrt(H//(g*g)-b*y*y)
            for x in range(1,19):
                c=(x*x+b*y*y)*g*g
                if gcd(c,2*b)!=1 or b==3 and c%9!=1:continue
                n+=k*((M+18-x)//18)
    return n

def sample(b,D,N):
    B=(2**(113-b%2-10*(b%3==0))-1)//b**3+1
    cap=isqrt(B//(D+1)**3)
    rand=Random(197)
    n=small=survive=steps=old=longest=0
    while n<N:
        x=rand.randrange(1,1+isqrt(cap))
        y=rand.randrange(1,1+isqrt(cap//b))
        c=x*x+b*y*y
        if c>cap or gcd(x,y)!=1 or gcd(c,2*b)!=1 or b==3 and c%9!=1:continue
        n+=1
        if not cube_gate(x,c,101):continue
        small+=1
        if not cube_gate(x,c,c):continue
        survive+=1
        k,h=cases(b,x,y,cut(B//(c*c),3),survive<=100)
        steps+=k;old+=4+2*h;longest=max(longest,h)
    print('b,D,c,eligible',b,D,cap,size(b,cap),'sample,gates',N,small,survive,
          'old nodes, jumps, max mediants',old,steps,longest,'jumps/accepted',round(steps/survive,1))
if __name__=='__main__':
    for b,k in ((2,24),(3,20)):sample(b,2**k,400)
