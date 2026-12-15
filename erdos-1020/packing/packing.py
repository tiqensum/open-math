"""Maximize the elementary packing bound over distances in exact integers."""
from math import comb as C

def bound(r,s=3,n=None):
    if n is None:
        n=(s+1)*r+1
    if s<2 or r<2 or n<(s+1)*r:
        raise ValueError("Need s,r >= 2 and n >= (s+1)r")
    N=n-s-r
    M=C(N,r-1)
    best=(M,1,0)
    V=0
    for d in range(1,r+1):
        V+=C(r,d-1)*C(N,d-1)
        if V>=M:
            break
        I=C(N-d,r-1)
        if I==0:
            raise ArithmeticError("Disjoint pools would contradict e > h by unlimited packing")
        T=min(1+M//(s*I),2+2*(M-V)//(s*I))
        best=max(best,(T*M-s*C(T,2)*I,T,d))
    return best

if __name__=="__main__":
    for r in [8,9,12,15,20,30,50,100]:
        h,T,d=bound(r)
        M=C(3*r-2,r-1)
        print(r,T,d,h//M,h+1)
