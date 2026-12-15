"""Run with Python 3.9+ from anywhere. No dependencies."""
import json
from pathlib import Path
from fractions import Fraction
from functools import lru_cache

# A rooted tree is the multiset of its child trees. Enumerate by induction.
@lru_cache(None)
def trees(n):
    choices = sorted((s,k) for k in range(1,n) for s in trees(k))
    def forests(left, start):
        if left == 0:
            yield ''
        for i in range(start,len(choices)):
            t,k = choices[i]
            if k<=left:
                for rest in forests(left-k,i):
                    yield t+rest
    return {'('+s+')' for s in forests(n-1,0)}

def verify(s,w):
    parents, stack = [], []
    for c in s:
        if c=='(':
            parents.append(stack[-1] if stack else -1)
            stack.append(len(parents)-1)
        else:
            stack.pop()
    m=len(parents)-1
    if len(w)!=m or any(type(x)!=int or x<0 for x in w):
        return False
    # x0 = -sum(x1,...,xm). Build twice sum w_i x_i (x_i - x_parent).
    A=[[Fraction(0) for j in range(m)] for i in range(m)]
    for i,p in enumerate(parents[1:]):
        A[i][i]+=2*w[i]
        for j in range(m):
            b = w[i] if p==0 else -w[i]*int(p==j+1)
            A[i][j]+=b
            A[j][i]+=b
    for k in range(m):
        if A[k][k]<=0:
            return False
        for i in range(k+1,m):
            for j in range(k+1,m):
                A[i][j]-=A[i][k]*A[k][j]/A[k][k]
    return True

data=json.loads(Path(__file__).with_name('trees.json').read_text())
expected=set()
for n in range(3,11):
    cases=trees(n)
    expected.update(cases)
    for s in cases:
        if not verify(s,data[s]):
            raise ValueError(s)
    print('Dimension',n-1,'passed',len(cases))
if set(data)!=expected or len(trees(10))!=719 or verify(s,[0]*9):
    raise ValueError('Coverage or negative control failed')
print('PASS',len(expected),'certificates and zero-weight negative control')
