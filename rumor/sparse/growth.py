"""Check every local two-bit and eight-bit lift through suffix depth 20."""
from collections import Counter
from sieve import classes

# A length-20 word restricts to each shorter length. Every witness word
# extends freely by adding zeros, so projection gives the exact smaller sets.
full = classes(20)
allowed = {L: {x % (1 << L) for x in full} for L in range(4,21,2)}
assert allowed[4] == {11,15}
print("L  parents  min2  min8")
for L in range(4,20,2):
    counts = Counter(x % (1 << L) for x in allowed[L+2])
    assert set(counts) == allowed[L]
    for m, n in counts.items():
        assert n >= (2,3,4,3)[((m-L+1)//2) % 4]
    eight = "-"
    if L <= 12:
        deep = Counter(x % (1 << L) for x in allowed[L+8])
        assert set(deep) == allowed[L]
        eight = min(deep.values())
        assert eight >= 72
    print(L,len(counts),min(counts.values()),eight)
