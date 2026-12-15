"""Exact disjoint-plus-incidence tests for each displayed threshold."""
from math import comb
from fractions import Fraction as F

def check(r,cut,mu):
    v=4*r-2
    k=r-1
    alpha=F(v-k,3*r)
    t=F(r,v-r)
    z=t*F(r-1,v-r-1)
    b=F(k*(v-r),r*(v-k))
    c=b*F((k-1)*(v-r-1),(r-1)*(v-k-1))
    L=alpha*max(b*(t-mu)**2,c*(z+mu)**2)
    p=F(cut,comb(v,r))
    q=alpha*p
    assert q<F(1,5)
    def diff(p):
        q=alpha*p
        return (F(1,3)-(1+mu)*q)**2-L*(1-p)*(1-q)
    assert diff(p)>0
    assert diff(p+F(1,comb(v,r)))<0
    # All larger v use the simpler rescaled coefficient.
    L=alpha*b*(t-F(1,9))**2
    q*=F(v+1-k,v+1)
    assert (F(1,3)-F(10,9)*q)**2>L*(1-q)
    print('rank',r,'minimum exterior count',cut+1)

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Use assertions")
    check(8,841355,F(133363789,10**9))
    check(9,7420239,F(130454583,10**9))
