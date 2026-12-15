"""Exact rational certificates for the standard threshold families at n=4r+1."""
from math import comb as C
from fractions import Fraction as F

def spectrum(N,s):
    # Transform between s-sets and (s+1)-sets on N elements.
    if s==0:
        return [(F(1),F(1))]
    out=[(F(1),F(1))]
    for a in range(s):
        t,b=out[-1]
        out.append((-t*F(s+1-a,N-s-1-a),b*F((s-a)*(N-s-1-a),(s+1-a)*(N-s-a))))
    return out

def limits(r,j,mu=F(1,9)):
    n=4*r+1
    m=4*j-1
    v=n-m
    w=[C(m,i)*C(v,r-i) for i in range(r+1)]
    D=C(n,r)-C(n-3,r)
    A,B=sum(w[:j]),w[j]
    gap=D+1-sum(w[j:])
    assert gap>0 and A>gap
    L=max(b*c*(mu+t*u)**2 for i,(t,b) in enumerate(spectrum(m,j-1))
          for k,(u,c) in enumerate(spectrum(v,r-j)) if i+k)
    assert 3*(1+mu)*(A-gap)>B
    def excluded(h):
        p=F(h+gap,A)
        q=F(h,B)
        z=F(1,3)-(1+mu)*q
        return z>0 and p*z*z>L*(1-p)*q*(1-q)
    lo,hi=0,B
    while hi-lo>1:
        h=(lo+hi)//2
        if excluded(h):lo=h
        else:hi=h
    assert excluded(lo) and not excluded(hi) and hi+gap<A
    return hi,hi+gap

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for r in (8,9):
        for j in range(1,r+1):
            print(r,j,*limits(r,j))
