"""Compare the predicted missing representatives with direct two-step iteration."""
total = missing = 0
for t in range(1, 2001):
    reached = set()
    for s in range(t):
        x = 2*s % (2*t)
        y = 2*x % (2*t+1)
        reached.add(y % (t+1))
    gaps = set(range(1,t+1)) - reached
    expected = {r for r in range(1,t+1) if
        (t%4 <= 1 and r == t-2) or
        (t%4 == 0 and r%4 == 1) or
        (t%4 == 2 and r%4 == 2) or
        (t%4 == 3 and r%4 >= 2) or t == 1}
    assert gaps == expected, (t, gaps ^ expected)
    total += t
    missing += len(gaps)
print(total, missing, missing-1)
