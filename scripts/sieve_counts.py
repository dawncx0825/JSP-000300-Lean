"""Count (A,X,C) ranges arithmetically without traversing the C values."""
def count(top, split):
    rows=removed=0
    for a in range(1,837):
        for x in range(a//2+1):
            hi=(top+x*x-1)//a
            lo=max(a,(split+x*x+a-1)//a)
            rows+=max(0,hi-a+1)
            if hi<lo:continue
            if a%3:
                r=pow(a,-1,3)*x*x%3
                removed+=(hi-r)//3-(lo-1-r)//3
            elif x%3==0:
                removed+=hi-lo+1
    return rows,rows-removed
old=count(2**19+1,2**19+1)[1]
print('old',old)
for top in [416128,147456,131072,65536,32768]:
    total,left=count(top,82944 if top<416128 else top)
    print('b <',top,'raw',total,'after 3 sieve',left,'decrease',f'{100*(old-left)/old:.3f}%')
