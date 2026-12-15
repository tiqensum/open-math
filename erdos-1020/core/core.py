"""Integer endpoint checks and a direct construction check. Python 3.10+."""
from math import comb
from fractions import Fraction as F
def cap(r,i,h):
    m=4*r-1
    K=comb(m,r)
    a=9*r*(r-i)*h*(K-h)
    return F(comb(m,r-i)*a,a+(m-r)*(m-r+i)*(K-3*h)**2)
def check(r,limit,cut):
    m=4*r-1
    K=comb(m,r)
    D=comb(m+2,r)-comb(m-1,r)
    gap=D+1-K
    assert 0 < 8*cut < K
    assert 2*cap(r,1,limit)+cap(r,2,limit)<gap+limit
    for h in range(limit+1,cut+1):
        assert 2*int(cap(r,1,h))+int(cap(r,2,h))<gap+h
    h=cut+1
    assert 2*int(cap(r,1,h))+int(cap(r,2,h))>=gap+h
    print('r',r,'missing inside',h,'touching outside',gap+h)
    # All teams meeting a triple. The fullest core contains that triple.
    assert comb(m-3,r)>=h
    assert D - (K-comb(m-3,r))>=gap+h-1
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    check(8,909630,909632)
    check(9,8072869,8072869)

def margin(r):
    t=F(27,250)
    excess=F((r-2)*(r-1),3*(3*r+1)*(4*r-1))
    u=F(r-1,3*(3*r+1))
    def f(i):
        a=F(9*r*(r-i),(3*r-1)*(3*r-1+i))
        return a*t*(1-t)/((1-3*t)**2+a*t*(1-t))
    return excess+t-F(2,3)*f(1)-u*f(2)

def polynomial(r):
    return (17461074276*r**4 + 1725763630056*r**3 + 690125200292*r**2
            - 1631608961205*r + 407950415158)

def denominator(r):
    return 750*(4*r-1)*(51873*r-23312)*(311238*r**2-108378*r-28561)

if __name__=='__main__':
    # Clearing the factors (3r+1)(4r-1) and both simplified
    # f denominators gives a polynomial identity of degree at most 5.
    for r in range(8,14):
        assert (3*r+1)*(margin(r)*denominator(r)-polynomial(r))==0
    assert 1725763630056 > 1631608961205
    for r in range(8,101):
        m=4*r-1
        K=comb(m,r)
        assert F(comb(m+2,r)-comb(m-1,r)-K,K)==F((r-2)*(r-1),3*(3*r+1)*(4*r-1))
        for k in range(1,r):
            a=F(9*r*k,(m-r)*(m-k))
            assert a<=1 and a*F(7,25)<F(3*k,10*r)
            assert F(3*k,10*r)<1-F(comb(m-1,k),comb(m+2,k))
    print('Uniform margin identity and sample layer checks passed')
