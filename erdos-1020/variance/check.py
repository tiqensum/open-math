"""Exact comparisons for disjoint pairs of missing teams. Python 3.10+."""
from fractions import Fraction as F
from math import comb as C

def cap(r, i, q):
    m = 4*r-1
    k = r-i
    if k == 0:
        return F(0)
    b = F(r, m-r)
    c = b*F(r-1, m-r-1)
    L = b*F(k, m-k)
    L2 = L*F((r-1)*(k-1), (m-r-1)*(m-k-1))
    V = q*(1-q)
    W = L2*V+(L-L2)*(q*q+c*V)/(b+c)
    assert W == k*q*(r*(r-1)+q*(8*r*r-5*r+1-k*(3*r-1)))/((3*r-1)*(4*r-2-k)*(4*r-1-k))
    return W/(W+(F(1,3)-q)**2)

def rank_check(r, H):
    m = 4*r-1
    K = C(m,r)
    E = C(m+2,r)-C(m-1,r)+1-K
    def u(i,h):
        return C(m,r-i)*cap(r,i,F(h,K))
    assert E>0 and 6*(H+2)<K
    assert 2*u(1,H)+u(2,H)<H+E
    for h in [H+1,H+2]:
        assert (2*int(u(1,h))+int(u(2,h)) < h+E) == (h==H+1)
    print('rank',r,'minimum missing',H+2,'minimum outside',H+2+E)

def margin(r):
    t = F(3,20)
    d = F((r-2)*(r-1),3*(3*r+1)*(4*r-1))
    return d+t-F(2,3)*cap(r,1,t)-F(r-1,3*(3*r+1))*cap(r,2,t)

def denominator(r):
    return 60*(4*r-1)*(351*r*r-312*r+82)*(702*r**3-378*r*r+52*r+27)

coeff = [219359368500,147194741440,40144679673,5638351154,422391690,15415416,193752]
if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rank_check(8,1266619)
    rank_check(9,11260958)
    assert all(x>0 for x in coeff)
    for r in range(8,16):
        assert (3*r+1)*(denominator(r)*margin(r)-sum(x*(r-8)**j for j,x in enumerate(coeff))) == 0
    assert F(2,3)*F(24,23)*(F(5,54)+F(7,12)) < F(12,25) < F(18,33)
    print('All eight interpolation samples and the extension constants passed')
