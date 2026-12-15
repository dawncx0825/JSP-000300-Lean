"""Instrument OpenAI check.cpp for a restricted diagnostic, never a proof of coverage."""
from pathlib import Path
from collections import Counter,defaultdict
from hashlib import sha256
import subprocess
src=Path('reference/check.cpp').read_text()
assert sha256(src.encode()).hexdigest()=='7f24de33a7cf012dcf6102b7abb4f8d8c294f7b43b37acfdb84cc502c0fb454e'
rows=[list(map(int,l.split())) for l in Path('certificates/pairs.tsv').read_text().splitlines()[1:]]
norms=defaultdict(set)
for n,a,b,c,d,p,hits in rows:
    # Each possible representation has D=c/r^3, E=d*r^2 for r^3 dividing c.
    r=1
    while r**3<=c:
        if c%r**3==0:
            for exponent,m in [(3,c//r**3),(2,d*r*r)]:
                if m**5 <= (2**114)//b**3+1:norms[b,exponent].add(m)
        r+=1
src=src.replace('Z b;', 'Z b,aa,xx,cc,mm;')
src=src.replace("void hit(Z f,Z m,int d){","V chosen; void hit(Z f,Z m,int d,V point){")
src=src.replace('V c=power(shortpt,5-d);','chosen=shortpt; V c=power(shortpt,5-d);')
src=src.replace('array<Z,d+1> f){','array<Z,d+1> f,V u,V v){')
src=src.replace('hit(f[0],q[0],d);\n        visit<d>(q,f);','hit(f[0],q[0],d,u);\n        visit<d>(q,f,u,v);')
src=src.replace('hit(f[0],q[0],d);','V mid=u+v,lu=u,lv=mid; u=mid; hit(f[0],q[0],d,mid);')
src=src.replace('swap(l,q); swap(g,f);','swap(l,q); swap(g,f); swap(lu,u); swap(lv,v);')
src=src.replace('visit<d>(l,g);','visit<d>(l,g,lu,lv);')
src=src.replace('++count_hit;' ,r'''++count_hit;
        printf("%lld%018lld %lld %lld %lld %lld %d %lld %lld %lld %lld %lld %lld %lld\n",
        (Z)(n/1000000000000000000LL),(Z)(n%1000000000000000000LL),b,aa,xx,cc,d,mm,m,f,narrow(chosen.x),narrow(chosen.y),narrow(point.x),narrow(point.y));
        return;''')
cases=[]
for (b,r),ns in norms.items():
    cases.append(f'(b=={b} && d=={r} && ('+' || '.join(f'm=={m}LL' for m in sorted(ns))+'))')
src=src.replace('if(gcd(j,k)==1)', 'mm=m; if(('+' || '.join(cases)+') && gcd(j,k)==1)')
src=src.replace('if(b>top) break;', 'if(b>1022) break; if ('+' && '.join('b!='+str(b) for b in sorted({r[2] for r in rows}))+') continue; aa=a;xx=x;cc=c;')
src=src.replace('u.x=gcd(u.x,w.x);','u.x=gcd(narrow(u.x),narrow(w.x));')
Path('build').mkdir(exist_ok=True)
Path('build/diagnostic.cpp').write_text(src)
subprocess.run(['clang++','-std=gnu++17','-O2','build/diagnostic.cpp','-o','build/diagnostic'],check=True)
data=subprocess.check_output(['build/diagnostic','1','37'],text=True)
obs=[]
for line in data.splitlines():
    if line.startswith('passed'):continue
    n,b,A,X,C,r,m,k,f,u,v,j,l=map(int,line.split())
    D,E=(m,k) if r==3 else (k,m)
    assert A*C-X**2==b and D*D*E**3==n+1 and abs(f)==1
    tx,ty,sx,sy=(u,v,j,l) if r==3 else (j,l,u,v)
    assert tx*tx+b*ty*ty==A**3*D and sx*sx+b*sy*sy==A**2*E
    R,I=1,0
    for x,y in [(tx,ty)]*2+[(sx,sy)]*3:
        R,I=R*x-b*I*y,I*x+R*y
    assert R==f*A**6 and b*I**2==n*A**12 and I%A**6==0
    obs.append((n,b,A,X,C,D,E,'t' if r==3 else 's',f,tx,ty,sx,sy,I//A**6))
assert Counter((n,b) for n,b,*_ in obs)==Counter({(n,b):count for n,a,b,c,d,p,count in rows})
Path('certificates/visits.tsv').write_text('n\tb\tA\tX\tC\tD\tE\tshort\tsign\ttx\tty\tsx\tsy\th\n'+''.join('\t'.join(map(str,v))+'\n' for v in sorted(obs)))
print('restricted diagnostic:',len(obs),'hits')
print('A histogram',Counter(row[2] for row in obs))
for i in [2,5,7,8,9,14]:
    print('first',i,'columns:',len(set(row[:i] for row in obs)),'distinct')
for n,a,b,c,d,p,count in rows:
    if count>=8 or n==8 or b==1022:
        print('center',n)
        for row in sorted(obs):
            if row[0]==n: print(row[1:])
