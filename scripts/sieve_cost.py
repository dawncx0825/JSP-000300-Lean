"""Exact counts for proposed arithmetic supersets. Only the cut estimates use floating logs."""
from math import exp,log

def estimate(lo,charge2,charge3):
    return exp((10.607+charge2*log(2)+charge3*log(3)-1.04577*log(lo))/.34258)
def rounded(r):
    return min(2**i*3**j for i in range(20) for j in range(13) if 2**i*3**j>r)
def bounds(lo):
    return [rounded(estimate(lo,v,2.021)) for v in [.54,.76,.16]]+[rounded(estimate(lo,.76,.91))]
def count(lo,hi,caps):
    two,odd,other,act=caps
    total=0
    maxn=0
    for a in range(2,odd):
        for r in range(12):
            if r%4==0 or (r%2 and a%2):continue
            if a*r%3==0:
                if lo>=82944 or a>=act:continue
            elif a%9 not in (1,8) or a>=(odd if a%2 else two if a%4==2 and r%2 else other):continue
            total+=(hi-1-r)//12-(lo-1-r)//12
            maxn=max(maxn,a*a*(hi-1)**3+1)
    return total,maxn
if __name__=='__main__':
    for k in [16,15,14]:
        low=2**k
        points=[low,low//8*9,low//64*81,low//2*3,low//16*27,low//128*243,low*2]
        total=0
        peak=0
        for lo,hi in zip(points,points[1:]):
            caps=bounds(lo)
            if k==16:caps[-1]=6
            cnt,maxn=count(lo,hi,caps)
            total+=cnt
            peak=max(peak,maxn)
            print(lo,hi,caps,cnt)
        print('sum',k,total,'ratio',round(total/226213,3),'est sec',round(total*66.33/226213),'min k near',round(peak**.2))
