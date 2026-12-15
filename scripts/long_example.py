"""Diagnostic cost and hits for fixed long-vector cones at the full height."""
def cut(n,r):
    l,h=0,n+1
    while l+1<h:
        m=(l+h)//2
        if m**r<=n:l=m
        else:h=m
    return l
def split(v):
    l=[];r=[]
    while v:
        l.append(v[0]);r.append(v[-1])
        v=[a+b for a,b in zip(v,v[1:])]
    return l,r[::-1]
def visit(q,f,limit):
    stack=[(q,f,1)];depth=total=0;hits=[]
    while stack:
        q,f,i=stack.pop()
        depth=max(depth,i);total+=1
        l,r=split(q);x,y=split(f)
        if l[-1]>limit or ((min(f)>=0 or max(f)<=0) and abs(x[-1])>=2):continue
        if abs(x[-1])==1:hits.append(l[-1])
        stack += [(l,x,i+1),(r,y,i+1)]
    return depth,total,sorted(hits)
if __name__=="__main__":
    for b,m,r,q,f in [(1,61,3,[1,0,1],[-11,60,11,-60]),(2,1,2,[1,0,2],[1,0,-2])]:
        limit=cut((2**114//b**3+1)//m**(5-r),r)
        depth,total,hits=visit(q,f,limit)
        print('b, short norm, exponent, limit, depth, visited, hits', b,m,r,limit,depth,total,hits)
        print('centers',[x**r*m**(5-r)-1 for x in hits])
