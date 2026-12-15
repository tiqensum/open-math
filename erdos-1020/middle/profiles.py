"""Exact search on all ordered three-block cuts. Python 3.10+, no dependencies."""
from math import comb as C
from itertools import combinations, combinations_with_replacement

def search(r, exterior, holes, expected):
    n = 4*r+1
    goal = C(n,r)-C(n-3,r)
    clique = C(n-2,r)
    total = 0
    best = middle = 0
    minimum = goal+1
    for a,b in combinations(range(1,n),2):
        last = min(r,a)
        choices = []
        for x in range(last+1):
            lo,hi = max(x,r+b-n),min(r,x+b-a)
            # Each tuple gives row minimum, size, exteriors and core count.
            # A row without any selected profiles has sentinel n+1.
            opts = [(n+1,0,0,0)]
            size = ext = core = 0
            for y in range(hi,lo-1,-1):
                def mass(left,right):
                    def length(l,h):
                        return max(0,min(h,right)-max(l,left))
                    return (C(length(0,a),x)*C(length(a,b),y-x)
                            *C(length(b,n),r-y))
                size += mass(0,n)
                ext += mass(3,n)
                core += mass(0,n-2)
                opts.append((y,size,ext,core))
            choices.append(opts)
        # Only quadruples with sum(x) <= a can pass. Finalize each
        # quadruple when its largest x-row has been decided.
        tests = [[] for _ in choices]
        for i,j,k,l in combinations_with_replacement(range(last+1),4):
            if i+j+k+l<=a:
                tests[l].append((i,j,k))
        def visit(x,previous,count,e,g):
            nonlocal total,best,middle,minimum
            if x==last+1:
                total += 1
                best = max(best,count)
                if e>=exterior and clique-g>=holes:
                    middle = max(middle,count)
                lost = max(0,holes-clique+g)
                minimum = min(minimum,max(goal+1-count+lost,exterior-e))
                return
            for y,w,x0,c0 in choices[x]:
                if previous and previous[-1]<=n and y>max(x,previous[-1]):
                    continue
                p = previous+[y]
                if any(p[i]+p[j]+p[k]+y<=b for i,j,k in tests[x]):
                    continue
                visit(x+1,p,count+w,e+x0,g+c0)
        visit(0,[],0,0,0)
    def seven(N,S):
        return sum(C(S,i)*C(N-S,r-i) for i in range(2,min(r,S)+1))
    assert seven(n-3,4)>=exterior and clique-seven(n-2,7)>=holes
    assert best==goal and middle==seven(n,7)
    assert minimum==goal+1-middle==expected
    print('rank',r,'cuts',C(n-1,2),'leaves',total,'max',best,
          'middle',middle,'low-density',minimum,'distance',(minimum+2)//3)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    search(8,467182,909633,313951)
    search(9,3281901,8072870,2826370)
