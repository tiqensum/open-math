from itertools import product
from math import prod,comb as C
from scipy.optimize import linprog
import numpy as np
def sizes(a,b,c):
 for x in range(min(a,b,c)+1):
  for y in range(min(a,b)-x+1):
   for z in range(min(a-x-y,c-x)+1):
    for w in range(min(b-x-y,c-x-z)+1):
     yield (x,y,z,w,a-x-y-z,b-x-y-w,c-x-z-w)
def gen(r,m):
 k=r-1
 m=m+(3*r-2-sum(m),)
 def hit(p):
  x,y,z,w,a,b,c,_=p
  return x+y+z+a>0 and x+y+w+b>0 and x+z+w+c>0
 pts=[q+(k-sum(q),) for q in product(*(range(t+1) for t in m[:-1])) if 0<=k-sum(q)<=m[-1] and hit(q+(0,))]
 idx={p:i for i,p in enumerate(pts)}
 cap=[3*prod(C(x,y) for x,y in zip(m,q)) for q in pts]
 rows=[]
 for i,p in enumerate(pts):
  left=[x-y for x,y in zip(m,p)]
  for q in product(*(range(t+1) for t in left[:-1])):
   s=q+(k-sum(q),)
   j=idx.get(s,-1)
   if j<i:continue
   rem=[x-y for x,y in zip(left,s)]
   for t in range(8):
    if rem[t]<=0:continue
    rem[t]-=1
    h=idx.get(tuple(rem),-1)
    if h>=j:rows.append((i,j,h))
    rem[t]+=1
 if not rows:return pts,rows,cap,None
 X=np.array([[p.count(i) for i in range(len(pts))] for p in rows])
 sol=linprog(-np.ones(len(rows)),X.T,cap)
 return pts,rows,cap,sol
if __name__=='__main__':
 for r,ms in [(8,(4,4,4)),(9,(4,4,5)),(9,(4,4,4))]:
  L=[]
  for m in sizes(*ms):
   pts,rows,cap,sol=gen(r,m)
   L.append((-sol.fun if sol else 0,m,len(pts),len(rows)))
  print(r,ms,len(L),sorted(L)[:4],max(L))
