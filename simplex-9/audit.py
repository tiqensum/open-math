"""Independent simplex certificate audit. Python 3.9+, no external libraries.
Run python audit.py [path/to/trees.json] (default beside this script).
Every test uses exact integers. Optimized Python is safe.
"""
import json
import sys
from pathlib import Path
from itertools import product
from math import factorial

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def unique(items):
    d = dict(items)
    require(len(items) == len(d), "duplicate JSON key")
    return d

def signature(parent):
    # Unordered rooted trees represented as nested tuples of child signatures
    children = [[] for _ in range(len(parent)+1)]
    for i in range(len(parent), 0, -1):
        children[parent[i-1]].append(tuple(sorted(children[i])))
    return tuple(sorted(children[0]))

def decode(key):
    # Number nodes at opening parentheses. Return parents in preorder.
    p, path = [], []
    for c in key:
        if c == '(':
            require(path or not p, 'extra root')
            p.append(path[-1] if path else None)
            path.append(len(p)-1)
        else:
            require(c == ')' and path, 'invalid closing')
            path.pop()
    require(p and not path, 'unbalanced')
    return p[1:]

def matrix(parent,w):
    # x_i = y_i - y_(i-1), with y_(-1)=y_m=0. Every zero-sum x
    # arises uniquely by taking y_i to be the partial sum through x_i.
    m=len(parent)
    B=[[int(i==j)-int(i==j+1) for j in range(m)] for i in range(m+1)]
    H=[[0]*m for _ in range(m)]
    for i,p in enumerate(parent,1):
        for j,a in enumerate(B[i]):
            if a:
                for k,b in enumerate(B[i]):
                    term=w[i-1]*a*(b-B[p][k])
                    H[j][k]+=term
                    H[k][j]+=term
    return H

def positive(H):
    # Laplace expansion along last row. det[mask] uses first popcount
    # rows and columns in mask. Require all leading principal minors > 0.
    det=[1]
    for mask in range(1,1<<len(H)):
        row=H[bin(mask).count('1')-1]
        m,total,sign=mask,0,1
        while m:
            j=m.bit_length()-1
            m-=1<<j
            total+=sign*row[j]*det[mask^(1<<j)]
            sign=-sign
        if mask & (mask+1)==0 and total<=0:
            return False
        det.append(total)
    return True

def audit(path):
    groups={n:set() for n in range(3,11)}
    data=json.loads(path.read_text(),object_pairs_hook=unique)
    for key,w in data.items():
        p=decode(key)
        n=len(p)+1
        require(n in groups and type(w)==list and len(w)==n-1 and
                all(type(x)==int and x>=0 for x in w),'invalid size or weights')
        s=signature(p)
        require(s not in groups[n], 'duplicate isomorphism class')
        groups[n].add(s)
        require(positive(matrix(p,w)), 'failed determinant test '+key)
    for n,actual in groups.items():
        # Every rooted tree admits a labeling by nondecreasing depth.
        # Thus all parent arrays p_i < i cover every isomorphism class.
        expected={signature(p) for p in product(*map(range,range(1,n)))}
        require(expected==actual, 'incomplete or spurious trees')
        print(n-1,'dimensions:',factorial(n-1),'parent arrays,',len(actual),'classes')
    require(not positive(matrix([0,1],[0,0])), 'zero form accepted')
    require(not positive(matrix([0,1],[1000,1])), 'indefinite form accepted')
    print('PASS:',len(data),'certificates and two negative controls')
if __name__=='__main__':
    audit(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('trees.json'))
