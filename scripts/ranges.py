"""Exact sizes of the reduced-form ranges before squarefree and gcd tests."""
top=2**19
total=0
bins=[0]*109
for a in range(1,837):
    i=a-1 if a<=10 else 10+(a-11)//10
    for x in range(a//2+1):
        size=max(0,(top+x*x)//a-a+1)
        total+=size
        bins[i]+=size
print('unfiltered reduced forms',total)
print('nonempty blocks',sum(n>0 for n in bins),'largest',max(bins))
print('old unfiltered b,d pairs',sum(2**38//b for b in range(1,top+1)))
