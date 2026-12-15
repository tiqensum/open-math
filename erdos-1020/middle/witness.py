"""Check that the numerical layer filters alone do not eliminate the fractional example."""
from math import comb as C
from layers import limits
def dead(r,t):
    # Track the number selected at the cut and at the current prefix.
    dp={(0,0):1}
    for i in range(1,4*r+2):
        nxt={}
        for (a,k),w in dp.items():
            for b in (0,1):
                if 4*(k+b)<=i:
                    key=(a+(b if i<=t else 0),k+b)
                    nxt[key]=nxt.get(key,0)+w
        dp=nxt
    return [dp.get((a,r),0) for a in range(r+1)]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for r in (8,9):
        n=4*r+1
        for j in range(1,r+1):
            t=4*j-1
            z=dead(r,t)
            w=[C(t,i)*C(n-t,r-i) for i in range(r+1)]
            h,e=limits(r,j)
            assert (3*r+2)*sum(z)==2*C(n,r)
            assert 2*(sum(w[:j])-sum(z[:j]))>=3*e
            assert w[j]+2*z[j]>=3*h
        print(r,'fractional mass passes the prefix counts')
