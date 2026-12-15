"""Exact simultaneous test of every threshold, for every pair of cuts."""
from math import comb as C
from itertools import combinations,combinations_with_replacement
from layers import limits

def search(r):
 n=4*r+1
 D=C(n,r)-C(n-3,r)
 L=[limits(r,j)[1] for j in range(1,r+1)]
 L[0]=max(L[0],{8:841356,9:7420240}[r])
 best=0
 loss=D+1
 count=0
 for a,b in combinations(range(1,n),2):
  choices=[]
  for x in range(min(r,a)+1):
   opts=[(n+1,0,[0]*r)]
   for y in range(min(r,x+b-a),max(x,r+b-n)-1,-1):
    parts=[(0,a,x),(a,b,y-x),(b,n,r-y)]
    weight=C(a,x)*C(b-a,y-x)*C(n-b,r-y)
    def outside(j):
     t=4*j-1
     fixed=0
     for left,right,k in parts:
      if right<=t:
       fixed+=k
      elif left<t:
       return weight//C(right-left,k)*sum(C(t-left,i)*C(right-t,k-i)
         for i in range(min(k,j-1-fixed)+1))
     return weight if fixed<j else 0
    opts.append((y,weight+opts[-1][1],[v+outside(j) for j,v in enumerate(opts[-1][2],1)]))
   choices.append(opts)
  tests=[[] for _ in choices]
  for i,j,k,l in combinations_with_replacement(range(len(choices)),4):
   if i+j+k+l<=a: tests[l].append((i,j,k))
  def rec(x,P,w,out):
   nonlocal best,loss,count
   if x==len(choices):
    count+=1
    miss=max(x-y for x,y in zip(L,out))
    loss=min(loss,max(miss,D+1-w))
    if miss<=0:best=max(best,w)
    return
   for y,weight,extra in choices[x]:
    if P and P[-1]<=n and y>max(x,P[-1]):continue
    Q=P+[y]
    if any(Q[i]+Q[j]+Q[k]+y<=b for i,j,k in tests[x]):continue
    rec(x+1,Q,w+weight,[u+v for u,v in zip(out,extra)])
  rec(0,[],0,[0]*r)
 print(r,count,best,loss,(loss+2)//3)

if __name__=='__main__':
 for r in (8,9):search(r)
