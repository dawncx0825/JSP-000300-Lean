from fraction_forms import *
from three_mask import mask,accept as passes
def profile(b):
    s=Counter()
    for a,x,y in forms(b):
        for h in range(3):
            if h==2 and (x==0 or 2*x==a):continue
            w=mask(b,a,x,h)
            for j,k,c,t in enumerate_t(b,a,x,h):
                s['raw']+=1
                if passes(w,j,k):
                    s['pass']+=1
                    s['symmetric']+=int(x==0 or 2*x==a)
    return s
if __name__=='__main__':
    for b in range(5,65):
        if lib['sf'](b):
            s=profile(b)
            print(b,len(list(forms(b))),s['raw'],s['pass'],s['symmetric'],flush=True)
