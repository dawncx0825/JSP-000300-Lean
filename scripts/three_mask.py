"""Per-cone masks checked by Erdos364.Three.Mask.valid."""
from functools import lru_cache
from fraction_forms import basis, ring

@lru_cache(None)
def mask(b,a,x,h):
    old = ring.b
    ring.b = b
    try:
        left,right = basis(b,a,x,3)[h:h+2]
        u,_,v,_ = basis(b,a,-x,2)
        def lin(u,v,j,k):
            return (j*u[0]+k*v[0], j*u[1]+k*v[1])
        def cube(s):
            return ring.prod(ring.prod(s,s),s)
        def bits(m):
            # Cubing modulo 9 depends only on residues modulo 3.
            # Cubing units modulo 7 yields 1 or -1.
            r = 3 if m==9 else 7
            rays = [(1,i) for i in range(r)]+[(0,1)]
            cs = [cube(lin(u,v,l,k)) for l,k in rays]
            out=0
            for j in range(m):
                for k in range(m):
                    t=lin(left,right,j,k)
                    z=ring.prod(t,t)
                    if any((z[0]*s[0]-b*z[1]*s[1])//(a**6)%m in (1,m-1) for s in cs):
                        out |= 1 << (j*m+k)
            return out
        w = bits(9) + (bits(7) << 81)
        assert w
        return w
    finally:
        ring.b = old

def accept(w,j,k):
    return not w or (w >> (j%9*9+k%9)) & (w >> (81+j%7*7+k%7)) & 1
