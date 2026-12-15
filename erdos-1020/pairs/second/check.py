"""Check the symbolic identity, witness counts, and three-support example."""
from math import comb as C
from fractions import Fraction as F

def difference(r):
    v=4*r-6
    low=4*C(v-2,r-2)+12*C(v,r-3)
    low+=sum(C(4,k)*C(3,l)*C(v,r-k-l) for k in (3,4) for l in (1,2,3))
    return C(v,r)-low

def poly(r):
    return 749*r**7-8656*r**6+25955*r**5-18991*r**4-29980*r**3+53495*r**2-24516*r+2520

def den(r):
    return 9*(2*r-3)*(3*r-5)*(3*r-4)*(3*r-2)*(3*r-1)*(3*r+1)*(4*r-7)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    # Clear the common falling and rising factorial denominators.
    # The result has degree at most 9. Ten values suffice.
    for r in range(8,18):
        assert F(difference(r),C(4*r-6,r)) == F(2*poly(r),den(r))
    coeff=[sum(C(k,j)*a*8**(k-j) for k,a in enumerate(
        [2520,-24516,53495,-29980,-18991,25955,-8656,749]) if k>=j)
        for j in range(8)]
    assert min(coeff)>0
    print('ascending coefficients',coeff)
    for r in (8,9):
        n=4*r+1
        tail=list(range(n-r,n-3))+[n]
        x=[1,6]+tail
        y=[3,5]+tail
        b=list(range(n-3-r,n-3))
        assert len(x)==len(y)==len(b)==r
        assert all(v>=i for i,v in enumerate(sorted(b+x+y+y),1))
        print(r,'excess',F(difference(r),2))
