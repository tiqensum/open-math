"""Fifth exterior certificate, standard library only. Run python3 fifth.py."""
from itertools import product, permutations
from math import comb as C, prod
if not __debug__:
 raise RuntimeError("Assertions must be enabled")

# Players in each cell belong to the subset of marks given by its bitmask.
masks=sorted([i for i in range(16) if i.bit_count()>=2],key=lambda i:-i.bit_count())
def patterns(t=(4,4,4,4),i=0,p=()):
 if i==len(masks):
  yield p+t
  return
 a=masks[i]
 for n in range(min(t[j] for j in range(4) if a>>j&1)+1):
  yield from patterns(tuple(v-(a>>j&1)*n for j,v in enumerate(t)),i+1,p+(n,))
masks_all=masks+[1,2,4,8]
syms=[[masks_all.index(sum((m>>j&1)<<perm[j] for j in range(4))) for m in masks_all] for perm in permutations(range(4))]
def reps():
 for p in patterns():
  if all(tuple(p[j] for j in perm)>=p for perm in syms):
   yield p
def build(p,k):
 free=3*k+1-sum(p)
 M=[(m,v) for m,v in zip(masks_all,p) if v]
 labels,nums=zip(*M)
 idx={}
 caps=[]
 for a in product(*(range(n+1) for n in nums)):
  if 0<=k-sum(a)<=free:
   mask=0
   for x,m in zip(a,labels):
    if x:mask|=m
   if mask==15:
    idx[a]=len(idx)
    caps.append(3*C(free,k-sum(a))*prod(C(n,x) for x,n in zip(a,nums)))
 rows=[]
 for u,i in idx.items():
  left=[n-x for n,x in zip(nums,u)]
  for v in product(*(range(n+1) for n in left)):
   j=idx.get(v,-1)
   if j<i:continue
   w=[n-x for n,x in zip(left,v)]
   if sum(w)<k:
    h=idx.get(tuple(w),-1)
    if h>=j:rows.append((i,j,h))
   for t,a in enumerate(w):
    if a:
     w[t]-=1
     h=idx.get(tuple(w),-1)
     if h>=j:rows.append((i,j,h))
     w[t]+=1
 # Verify each proposed row independently, including the unmarked cell.
 blocks = [q+(k-sum(q),) for q in idx]
 for row in rows:
  assert all(sum(blocks[i][j] for i in row)<=n for j,n in enumerate(nums+(free,)))
 best=0
 for seq in [rows,reversed(rows),sorted(rows,key=lambda row:sum(caps[i] for i in row))]:
  rem=caps[:]
  total=0
  for row in seq:
   w=min(rem[i]//row.count(i) for i in row)
   for i in row:rem[i]-=w
   total+=w
  assert min(rem)>=0 and sum(caps)-sum(rem)==3*total
  best=max(best,total)
 return best
assert len(list(patterns()))==4079 and len(list(reps()))==332
for k,h,target in [(7,449397,17784),(8,3164777,117123)]:
 ball=sum(C(k+1,i)*C(3*k+1,i) for i in range(4))
 assert h>=4*ball
 extra=min(build(p,k) for p in reps())
 assert extra==target
 print("rank",k+1,"extra holes",extra,"strict improvement requires",h+extra+1)
