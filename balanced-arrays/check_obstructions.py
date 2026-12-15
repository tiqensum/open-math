#!/usr/bin/env python3
"""Exact small checks used in CHEBYSHEV_TP_ATTACK.md."""

from __future__ import annotations

import itertools
from functools import lru_cache
from math import comb, factorial

import sympy as sp


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


def completions(n: int, k: int, j: int) -> int:
    """T_{n,k,j} from the Johnson-scheme conditioning formula."""
    p = n - 2 * k + j
    h = 2 * k - 2 * j
    return sum(
        factorial(h)
        // (factorial(r) * factorial(s) * factorial(h - r - s))
        * choose(p, k - r)
        * choose(p, k - s)
        for r in range(h + 1)
        for s in range(h - r + 1)
    )


def permutation_polynomial(n: int, permutation: tuple[int, ...]) -> sp.Poly:
    q = sp.symbols("q")
    coefficients = []
    for k in range(n // 2 + 1):
        intersection = len(set(range(k)).intersection(permutation[:k]))
        coefficients.append(completions(n, k, intersection))
    return sp.Poly(sum(value * q**k for k, value in enumerate(coefficients)), q)


def local_threshold_matrix() -> sp.Matrix:
    states = tuple(itertools.product((0, 1), repeat=2))
    return sp.Matrix(
        [[int(sum(left) <= sum(right)) for right in states] for left in states]
    )


def main() -> None:
    q = sp.symbols("q")
    polynomial = permutation_polynomial(8, (1, 0, 3, 2, 4, 5, 6, 7))
    expected = sp.Poly(1 + 62 * q + 225 * q**2 + 216 * q**3 + q**4, q)
    assert polynomial == expected
    assert sp.discriminant(polynomial.as_expr(), q) == -161574098288
    assert sp.count_roots(polynomial, -sp.oo, 0) == 2

    matrix = local_threshold_matrix()
    assert matrix == sp.Matrix(
        [[1, 1, 1, 1], [0, 1, 1, 1], [0, 1, 1, 1], [0, 0, 0, 1]]
    )
    tensor_square = sp.kronecker_product(matrix, matrix)
    assert tensor_square.extract((0, 1), (1, 4)).det() == -1
    print("PASS: exact Chebyshev/TP obstruction checks")


if __name__ == "__main__":
    main()
