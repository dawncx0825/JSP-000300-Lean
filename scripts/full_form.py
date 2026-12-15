"""Small reproducible example of both short-vector searches for one reduced form."""
from math import gcd,isqrt
from long_example import visit,cut
import nonprincipal as ring

def power(v,e):
    r=(1,0)
    for i in range(e):
        r=ring.prod(r,v)
    return r

def basis(a,x,e):
    k=x%a
    for i in range(1,e):
        k+=(-((k*k+ring.b)//a**i)*pow(2*k,-1,a)%a)*a**i
        assert (k*k+ring.b)%a**(i+1)==0
    u,v=ring.reduce_pair((a**e,0),(k,1))
    return [u,ring.add(u,v),v,(-u[0],-u[1])]

def trial(a,x,c):
    b=ring.b=a*c-x*x
    B=2**114//b**3+1
    H=cut(B,5)
    rays=[None,None,basis(a,-x,2),basis(a,x,3)]
    count=depth=0
    short=[]
    hits=[]
    for e in (3,2):
        d=5-e
        for u,v in zip(rays[e],rays[e][1:]):
            for j in range(1,1+isqrt(H*a**e//ring.dot(u,u))):
                for k in range(1+isqrt(H*a**e//ring.dot(v,v))):
                    if gcd(j,k)!=1:continue
                    w=ring.add(ring.add((0,0),u,j),v,k)
                    m=ring.dot(w,w)//a**e
                    if m>H:continue
                    short.append((e,m))
                    limit=cut(B//m**d,e)
                    for l,r in zip(rays[d],rays[d][1:]):
                        q=[ring.dot(y,z)//a**d for y,z in [(l,l),(l,r),(r,r)]]
                        f=[ring.prod(power(w,d),ring.prod(power(l,e-h),power(r,h)))[0]//a**6 for h in range(e+1)]
                        if abs(f[0])==1 and q[0]<=limit:hits.append((m,q[0]))
                        dep,n,hits0=visit(q,f,limit)
                        count+=n
                        depth=max(depth,dep)
                        hits.extend((m,i) for i in hits0)
    return b,H,rays[3][::2],rays[2][::2],short,depth,count,hits
if __name__=='__main__':
    for x in range(1,31):
        a,c=719,729
        b=a*c-x*x
        if any(b%(p*p)==0 for p in range(2,isqrt(b)+1)):continue
        result=trial(a,x,c)
        if result[-2]<150:
            print(a,x,c,result)
            break
