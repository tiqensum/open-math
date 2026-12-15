"""Check sufficient conditions for transfers. No floating point, no dependencies."""
from math import comb as C

def check(r,d):
    k=r-1
    c=d//3
    # Work in units M/C(N,d), so I becomes the following integer.
    I=C(2*k+1,d)
    R=[0]*(k+1)
    Z=0
    for a in range(c,min(k,d-c)+1):
        for b in (d-a,d-a-1):
            if c<=b<=k and (r!=11 or min(a,b)>=3):
                w=6*C(k,a)*C(k,b)
                Z+=w
                R[a]+=w
                R[b]+=w
    assert Z>=3*I, (r,d)
    # Flow numerator over common denominator Z.
    F=0
    for i in range(c,min(k,d-c)+1):
        F+=2*I*Z*((3-d%3) if i==c else d%3 if i==c+1 else 0)-R[i]*3*I
        available=2*C(k,i)*(C(2*k,d-1-i)-2*C(k,d-1-i))
        assert 0<=F<=available*Z, (r,d,i)
    assert F==0

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Do not disable assertions")
    for r in range(10,768):
        d=max(8,9 if r==12 else 0,(2*r+2)//3)
        if r==10:
            d=r-2
            cap=max(sum(C(3+2*i,b)*C(4*r-5-2*i,r-b) for b in range(3+i,min(r,3+2*i)+1)) for i in range(r-2))
        else:
            cap=C(4*r-2,d-1)
        assert cap<C(3*r-2,r-1),r
        check(r,d)
    print("Verified 758 rank checks (10 through 767)")
