"""Check the 27 representatives at n=55 by direct iteration."""
for seed in range(1, 28):
    value = seed
    for step in range(1, 12176):
        value = 2 * value % (55 + step)
        if value == 0:
            print(seed, step)
            break
    else:
        raise AssertionError(seed)
