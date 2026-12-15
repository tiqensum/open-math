"""Independent check of the finite window bound on an actual binary path."""
def blocks(n, seed, d):
    K = 2**d
    width = 4*d + 9
    starts = (K+1)*(K+width)
    assert width <= K and n+1 <= K*K
    x = seed
    # Window 1 starts after one update. Approximation is unnecessary.
    x = 2*x % (n+1)
    word = 0
    seen = set()
    for i in range(1, starts+width):
        if i <= starts and x == 0:
            return None
        m = n+i+1
        word = (2*word + int(2*x >= m)) % (1 << width)
        x = (2*x) % m
        if i >= width:
            seen.add(word)
    assert len(seen) > K
    return starts, width, len(seen), K

if __name__ == '__main__':
    for n, seed, d in [(55,26,6),(57,26,6)]:
        result = blocks(n, seed, d)
        assert result is not None
        print(n, seed, result)
