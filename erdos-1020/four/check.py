"""Standalone exact checker for third and fourth forced exterior counts."""
from itertools import product
from fractions import Fraction
from math import comb as C,prod,ceil
from pathlib import Path
import json
if not __debug__: raise RuntimeError("Assertions must be enabled")
groups={(8,4,2),(8,4,3),(9,4,2),(9,5,2),(9,4,3)}
results={g:{} for g in groups}
def totals(m):
 x,y,z,w,a,b,c=m[:7]
 return (x+y+z+a,x+y+w+b,x+z+w+c)
for r,d,n,m,cert in json.loads(Path(__file__).with_name('four.json').read_text()):
 region=m+[3*r-2-sum(m)]
 assert min(region)>=0 and len(region)==8
 pts=[q+(r-1-sum(q),) for q in product(*(range(t+1) for t in m)) if 0<=r-1-sum(q)<=region[-1] and min(totals(q))>=1]
 cap=[3*prod(C(x,y) for x,y in zip(region,q)) for q in pts]
 used=[0]*len(cap)
 val=0
 for row,num,den in cert:
  weight=Fraction(num,den)
  assert len(row)==3 and weight>0 and min(row)>=0
  assert all(sum(pts[j][i] for j in row)<=region[i] for i in range(8))
  for j in row:used[j]+=weight
  val+=weight
 assert all(x<=y for x,y in zip(used,cap))
 results[r,d,n][tuple(m)]=ceil(val)
for r,d,n in sorted(groups):
 if n==2:
  expected={(c,0,0,d-c,d-c,0,0) for c in range(d+1)}
 else:
  expected={(x,y,z,w,d-x-y-z,d-x-y-w,r-4-x-z-w)
    for x,y,z,w in product(range(d+1),repeat=4)
    if x+y+z<=d and x+y+w<=d and x+z+w<=r-4}
 assert set(results[r,d,n])==expected
 print(r,d,n,len(expected),min(results[r,d,n].values()))
def ball(r,d):return sum(C(r,i)*C(3*r-2,i) for i in range(d))
def cap(r,k):return max(sum(C(k+2*i,j)*C(4*r-2-k-2*i,r-j) for j in range(k+i,min(r,k+2*i)+1)) for i in range(r-k+1))
def M(r,d,n):return min(results[r,d,n].values())
assert 329648>2*ball(8,4)
assert 329648+M(8,4,2)>max(cap(8,2),3*ball(8,4))
assert 2119392>max(cap(9,3)+ball(9,4),ball(9,5))
assert 2119392+M(9,4,2)>cap(9,3)+ball(9,5)
assert 2119392+M(9,5,2)>cap(9,3)+ball(9,4)+ball(9,5)
print('minimum for strict improvement',334653+M(8,4,2)+M(8,4,3)+1,2119392+M(9,5,2)+M(9,4,3)+1)
