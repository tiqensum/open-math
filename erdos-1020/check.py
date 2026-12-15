"""Verify certificate rows with unbounded integer arithmetic. Run without -O."""
from math import comb as C
from ast import literal_eval
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
seen={}
for line in Path(__file__).with_name('rows.txt').read_text().splitlines():
    r,d,H,rows=literal_eval(line)
    assert all(len(p)==3 and all(0<=x<r for x in p) and sum(p) in (d-1,d)
               and type(w) is int and w>0 for p,w in rows)
    for i in range(r):
        assert sum(w*p.count(i) for p,w in rows)==3*(2 if i else 1)*C(d,i)*C(3*r-2-d,r-1-i)
    assert sum(w for p,w in rows)==H==2*C(3*r-2,r-1)-C(3*r-2-d,r-1)
    seen[r,d]=H
assert set(seen)=={(r,d) for r in [8,9] for d in range(r-2,r+1)}
for r in (8,9):
    v=4*r-2
    cap=max(sum(C(3+2*i,b)*C(v-3-2*i,r-b) for b in range(3+i,min(r,3+2*i)+1))
            for i in range(r-2))
    assert cap<C(3*r-2,r-1)
    print(r,'D',C(v+3,r)-C(v,r),'cap',cap,'minimum exterior count to beat D',
          min(h for (s,d),h in seen.items() if s==r)+1)
