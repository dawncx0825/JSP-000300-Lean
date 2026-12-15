"""Exploratory evaluation of the paper's interval formula. No rigorous inequalities."""
from math import log,pi,sqrt
gamma=0.5772156649015329
def bits(t,odd):
    x=8*t*t/3
    R=8*t/3-1/t
    psi=(x*(1-gamma+log(x/(x-1)))+log(x-1))/(2*(x-1))
    theta=psi-0.5*(log(2*pi)+1)
    Y=2-2/t
    Jinf=4/sqrt(3)-2/t
    A=Y-R/6
    if A<=0:return float('inf')
    C=R*(log(72)+log(x)+4*theta+log(2)/6+log(3)/2+.00009)
    loss=3*Y+.5319-2*Jinf if odd else 2*Y-Jinf
    return (C/log(2)+loss)/A
for odd in (False,True):
    print('v2',3 if odd else 2,'baseline',bits(sqrt(3),odd),'alternate',bits(1+sqrt(5/8),odd),
          'grid minimum', min((bits(i/10000,odd),i/10000) for i in range(15001,25001)))
