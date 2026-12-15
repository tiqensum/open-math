"""Exact checks for the suffix charges. No optimization package needed."""
from collections import Counter
from math import comb as C, prod
from pathlib import Path

def general(r):
    z=4*r-6
    def w(i,k):
        return C(3,i)*C(4,k)*C(z,r-i-k)
    a=w(1,2)+w(2,2)
    b=sum(w(i,k) for i in (1,2) for k in (3,4))
    E=w(0,0)
    coeffs=[
        [81236736,61985088,19637100,3305394,311688,15606,324],
        [108803520,86691528,28707738,5056731,499641,26253,573],
        [6838272,6315264,2390880,476460,52833,3096,75]]
    den=prod(3*r-5+i for i in range(6))
    for diff,cs in zip((w(1,1)-a,w(1,0)-b,a+b-E),coeffs):
        assert den*diff==E*sum(c*(r-8)**i for i,c in enumerate(cs))
        assert min(cs)>0
    if r in (8,9):
        print(r,'four-label charge',a+b,'exterior count',E)

def check(r,K):
    n=4*r+1
    used=Counter()
    gain=Counter()
    prefix="flow" if K==6 else "extra"
    path=Path(__file__).with_name(f"{prefix}{r}.txt")
    for line in path.read_text().splitlines():
        i,b,j,c,t,w=map(int,line.split())
        assert 2<=t<=K<=r+2 and w>0
        single=(i,b)==(j,c)
        assert single or i+j<=3
        used[i,b]+=w
        if not single:
            used[j,c]+=w
        for s in range(1,t+1):
            bits=(1<<s)-1
            assert (b&bits).bit_count()+(0 if single else (c&bits).bit_count())>=s-1
        gain[t]+=w
    for (i,b),w in used.items():
        assert 1<=i<=3 and 0<=b<2**K
        assert w<=C(3,i)*C(n-3-K,r-i-b.bit_count())
    for t in range(2,K+1):
        if K==7:
            assert gain[t]>=C(n-3-t,r)-(C(n-4-t,r) if t<K else 0)+2
        else:
            assert 10000*gain[t]>=(10009 if r==8 else 10020)*(C(n-3-t,r)-(C(n-4-t,r) if t<K else 0))
    print(r,'verified',dict(sorted(gain.items())))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for r in range(8,15):general(r)
    for r in (8,9):
        check(r,6)
        check(r,7)
