"""Count a shifted family respecting all supports of size at most two."""
from collections import Counter
from math import comb as C

def test(r):
    n=4*r+1
    # state = team size so far, interior flag, still feasible multiplicities
    dp={(0,False,(1,2,3)):1}
    for t in range(1,n+1):
        k=min(r,max(0,t-(3*r-3)))
        nxt=Counter()
        for (j,inside,ms),w in dp.items():
            for bit in (0,1):
                a=j+bit
                if a>r or a+n-t<r:
                    continue
                flag=inside or (t<=3 and bit==1)
                remain=tuple(m for m in ms if m*k+(4-m)*a<=t)
                nxt[a,flag,remain]+=w
        dp=nxt
    D=C(n,r)-C(n-3,r)
    E=C(n-7,r)
    assert sum(dp.values())==C(n,r)
    H=sum(v for (_,flag,ms),v in dp.items() if flag and ms)
    return D,E,H,E-H
if __name__=='__main__':
    for r in range(3,17):print(r,*test(r))

def check_upper():
    from itertools import product
    from math import prod
    hist=Counter()
    for z in product((0,1),repeat=7):
        if not any(z[:3]):continue
        for m in (1,2,3):
            if (all((4-m)*sum(z[:t])<=t for t in (1,2,3)) and
                all((4-m)*sum(z[7-t:])>=t-1 for t in (2,3,4))):
                hist[sum(z)]+=1
                break
    assert hist=={2:2,3:10,4:12,5:15,6:7,7:1}
    coeff=(346308480,353840592,153409500,36627668,5205918,440786,20598,410)
    for r in range(8,16):
        den=prod(3*r-5+i for i in range(7))
        E=C(4*r-6,r)
        upper=sum(count*C(4*r-6,r-j) for j,count in hist.items())
        assert den*(E-upper)==E*sum(c*(r-8)**i for i,c in enumerate(coeff))
        assert test(r)[2]<=upper<E
    assert test(8)==(8031231,1562275,1049841,512434)
    assert test(9)==(71952364,14307150,9510202,4796948)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    check_upper()
    print('All checks passed')
