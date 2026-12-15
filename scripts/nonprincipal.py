"""A complete long-side example for the order of discriminant -4088."""
from math import isqrt
from long_example import visit

b,a,x=1022,27,2
s=(-69,-6)
def prod(u,v):
    r,t=u
    m,n=v
    return r*m-b*t*n,r*n+t*m
def dot(u,v):
    return u[0]*v[0]+b*u[1]*v[1]
def add(u,v,f=1):
    return u[0]+v[0]*f,u[1]+v[1]*f
def reduce_pair(u,v):
    while True:
        if dot(u,u)>dot(v,v):
            u,v=v,u
        d=dot(u,u)
        if dot(u,v)>0:v=(-v[0],-v[1])
        if -2*dot(u,v)<=d:
            return u,v
        v=add(v,u,(-2*dot(u,v)+d)//(2*d))
def witnesses(u,e):
    z=u
    w=[]
    for i in range(1,e+1):
        z=prod(z,(x,-1))
        assert all(r%a**i==0 for r in z)
        w.append(tuple(r//a**i for r in z))
    return w
if __name__=='__main__':
    k=next(r for r in range(a**3) if (r*r+b)%a**3==0 and r%a==x)
    u,v=reduce_pair((a**3,0),(k,1))
    limit=isqrt((2**114//b**3+1)//57**3)
    print('u,v',u,v,'det',u[0]*v[1]-u[1]*v[0],'limit',limit)
    print('division witnesses',witnesses(u,3),witnesses(v,3))
    rays=[u,add(u,v),v,(-u[0],-u[1])]
    for l,r in zip(rays,rays[1:]):
        q=[];f=[]
        for y,z in [(l,l),(l,r),(r,r)]:
            h=prod(prod(y,z),prod(prod(s,s),s))[0]
            assert h%a**6==dot(y,z)%a**3==0
            q.append(dot(y,z)//a**3)
            f.append(h//a**6)
        print(l,r,q,f,'endpoint',abs(f[0])==1,'search',visit(q,f,limit))
