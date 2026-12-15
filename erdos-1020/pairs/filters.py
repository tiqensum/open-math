"""Optional cross-check against published count inequalities. No imports needed."""
from collections import Counter
from math import comb as C

def counts(r,d):
    n=4*r+1
    m=4*d-1
    dp={(0,False,0,(1,2,3)):1}
    for t in range(1,n+1):
        k=min(r,max(0,t-(3*r-3)))
        nxt=Counter()
        for (j,inside,b,ms),w in dp.items():
            for bit in (0,1):
                if j+bit>r or j+bit+n-t<r:
                    continue
                remain=tuple(a for a in ms if a*k+(4-a)*(j+bit)<=t)
                nxt[j+bit,inside or (t<=3 and bit==1),b+(t<=m)*bit,remain]+=w
        dp=nxt
    # First m players include L members of the pool [4,4r-3].
    L=min(m,4*r-3)-3
    def present(i):
        added=C(L,i)*C(4*r-6-L,r-i)
        return dp[r,True,i,()]+added
    return sum(present(i) for i in range(d)), C(m,d)*C(n-m,r-d)-present(d)

def check(r,ext,hole):
    for j,(e,h) in enumerate(zip(ext,hole),1):
        a,b=counts(r,j)
        assert a>=e and b>=h
        print(r,j,a,b)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    check(8,[841356,963690,1043935,1096651,1141412,1186713,1246408,1504133],
          [743790,649739,597390,580797,592798,639980,763431,1361626])
    check(9,[7420240,8574837,9260102,9695794,10050489,10387770,10753328,11259985,13516835],
          [6648810,5748467,5222782,4997044,4981734,5170986,5649888,6800045,12171930])
