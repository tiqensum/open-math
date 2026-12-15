import networkx as nx, numpy as np, cvxpy as cp, json
from fractions import Fraction
def tree(t,i,p=-1):
 return '('+''.join(sorted(tree(t,j,i) for j in t[i] if j!=p))+')'
def check(a):
 a=[[Fraction(int(z)) for z in row] for row in a]
 while a:
  assert a[0][0]>0
  a=[[r[j]-r[0]*a[0][j]/a[0][0] for j in range(1,len(a))] for r in a[1:]]
out={}
for n in range(3,11):
 B=np.vstack([-np.ones(n-1,dtype=int),np.eye(n-1,dtype=int)])
 for s in sorted({tree(t,i) for t in nx.nonisomorphic_trees(n) for i in t}):
  p=[]; stack=[]
  for c in s:
   if c=='(':p.append(stack[-1] if stack else -1);stack.append(len(p)-1)
   else:stack.pop()
  C=B[1:]-B[p[1:]]
  w=cp.Variable(n-1,nonneg=True); a=cp.Variable()
  M=cp.diag(w)@C
  prob=cp.Problem(cp.Maximize(a),[M+M.T >> a*np.eye(n-1),cp.sum(w)==1])
  prob.solve(solver='CLARABEL')
  v=np.maximum(0,np.rint(w.value*10**8).astype(int))
  D=v[:,None]*C
  check(D+D.T)
  out[s]=v.tolist()
 print(n,len(out),flush=True)
json.dump(out,open('trees.json','w'))
