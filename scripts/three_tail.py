"""Integer mirror of Three.gate, Three.gate3 and Three.stream.
The Lean proofs check the certificate stream independently of this generator.
"""
from math import gcd, isqrt

DEFAULTS = {2: (2**22, 2**105), 3: (2**19, 2**92)}


def gate(b, D, c, x, y):
    """D is the lower bound T+1 for d."""
    l = c*c*D**3
    if b == 2:
        p, m = (x+4*y) % 9, (x-4*y) % 9
        broad = p in (4, 5) or m in (4, 5)
        narrow = ((p in (3, 6) and m in (4, 5))
                  or (p in (4, 5) and m in (3, 6)))
        return ((l <= 2**105 and narrow) or
                (l <= 2**95 and c % 9 in (1, 8)) or
                (l <= 2**87 and broad))
    if b == 3:
        return l <= 2**92 and x % 9 in (1, 8) and y % 3 == 0
    raise ValueError("supported b are 2 and 3")


def vectors(b, T, H, start=1, length=None):
    """Yield (c,x,y) in Lean stream order over the selected interval of y."""
    cap = isqrt(H // (T+1)**3)
    stop = 1 + isqrt(cap // b)
    if length is not None:
        stop = min(stop, start + length)
    for y in range(start, stop):
        byy = b*y*y
        for x in range(1, 1 + isqrt(cap-byy)):
            c = x*x + byy
            if gate(b, T+1, c, x, y) and gcd(c, 2*b) == gcd(x, y) == 1:
                yield c, x, y


if __name__ == "__main__":
    for b, (T, H) in DEFAULTS.items():
        C = isqrt(H // (T+1)**3)
        print("b", b, "T", T, "H", H, "cap", C, "rows", isqrt(C // b),
              "vectors", sum(1 for _ in vectors(b, T, H)))
