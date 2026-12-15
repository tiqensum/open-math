"""Independent rolling images. Use raw transitions before folding every other step."""
def advance(t, seeds):
    return {(2*((2*x)%(2*t+2)))%(2*t+3)%(t+2) for x in seeds}

def counts(first=28,last=2000,depth=64):
    total=[0]*(depth+1)
    empty=[0]*(depth+1)
    for t in range(first,last+1):
        all_seeds=set(range(t+1))
        old=advance(t-1,range(t))
        new=all_seeds-old
        for d in range(depth+1):
            total[d]+=len(new)
            empty[d]+=not new
            if not new:
                for j in range(d+1,depth+1):
                    empty[j]+=1
                break
            old=advance(t+d,old)
            new=advance(t+d,new)-old
    print('Depth,distinct obligations,empty layers')
    for d in [0,1,2,3,4,8,16,32,64]:
        if d<=depth:
            print(d,total[d],empty[d],sep=',')
if __name__=='__main__':
    counts()
