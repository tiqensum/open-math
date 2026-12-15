"""Admissible absolute return times M modulo 2^L, for M >= L.
Positive.sieve_iff proves these are exact for paths with arbitrary legal
positive start at index M-L. At M=L the only legal starting state is 1.
"""
def classes(L):
    modulus = 1 << L
    # Reverse digit 0 is forced to one by parity. A encodes the L
    # reverse digits. B = sum_j j * 2^j * digit_j.
    def visit(j, A, B):
        if j == L:
            yield ((B - 1) * pow(A, -1, modulus)) % modulus
        else:
            yield from visit(j+1, A, B)
            yield from visit(j+1, A + (1 << j), B + (j << j))
    return set(visit(1, 1, 0))

def direct(M, L):
    states = set(range(1, M-L+2))
    for j in range(M-L+1, M+1):
        states = {1+(2*x-1)%j for x in states}
    return 1 in states

if __name__ == '__main__':
    for L in range(1, 21):
        allowed = classes(L)
        if L <= 8:
            for M in range(L, L+2**L):
                assert direct(M,L) == (M % 2**L in allowed)
        print(L, len(allowed), 2**L)
        if L == 8:
            print(sorted(allowed))
