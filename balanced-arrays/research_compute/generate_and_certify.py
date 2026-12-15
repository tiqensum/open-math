#!/usr/bin/env python3
"""Exact finite verification for the four-column balanced-array conjecture.

For n >= 0 and k >= 0, a(n,k) counts n x 4 zero-one matrices whose
row sums are at most two and whose four column sums are all k.  Put

    P_n(q) = sum_k a(n,k) q^k.

This program computes the coefficients by an exact binomial sum and then
constructs exact rational isolating intervals.  At every transition n -> n+1,
the new intervals lie in the alternating gaps between the old intervals.
Consequently the receipt certifies both simple negative roots and strict
consecutive interlacing throughout the requested finite range.

No floating-point arithmetic is used in the certificate chain.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import sys
import time
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
from pathlib import Path


def choose(n: int, r: int) -> int:
    return comb(n, r) if 0 <= r <= n else 0


def coefficients(n: int) -> list[int]:
    """Return [a(n,0), ..., a(n,floor(n/2))] using an exact binomial sum.

    Extract x_4 and then x_3 from

      (1 + e_1(x_1,...,x_4) + e_2(x_1,...,x_4))^n.

    The remaining bivariate extraction gives the inner q-sum below.
    """

    row: list[int] = []
    for k in range(n // 2 + 1):
        total = 0
        for m in range(min(k, n - k) + 1):
            cap = n - k - m
            inner = sum(
                choose(2 * m, h)
                * choose(cap, k - h)
                * choose(cap + 2 * m - h, k)
                for h in range(min(2 * m, k) + 1)
            )
            total += choose(k, m) * choose(n - k, m) * inner
        row.append(choose(n, k) * total)
    return row


def sign_at(poly: list[int], x: Fraction) -> int:
    """Exact sign of a polynomial at a rational, avoiding Fraction gcd costs."""

    numerator, denominator = x.numerator, x.denominator
    value = poly[-1]
    denominator_power = 1
    for coefficient in reversed(poly[:-1]):
        denominator_power *= denominator
        value = value * numerator + coefficient * denominator_power
    return (value > 0) - (value < 0)


def refine(
    poly: list[int], interval: tuple[Fraction, Fraction], steps: int
) -> tuple[Fraction, Fraction]:
    left, right = interval
    left_sign = sign_at(poly, left)
    right_sign = sign_at(poly, right)
    if not left < right or left_sign * right_sign >= 0:
        raise AssertionError("input interval does not strictly bracket a root")
    for _ in range(steps):
        middle = (left + right) / 2
        middle_sign = sign_at(poly, middle)
        if middle_sign == 0:
            # Give an exact rational root a strict sign-change neighborhood.
            epsilon = Fraction(1, 2 * middle.denominator)
            while sign_at(poly, middle - epsilon) * sign_at(
                poly, middle + epsilon
            ) >= 0:
                epsilon /= 2
            return middle - epsilon, middle + epsilon
        if left_sign * middle_sign < 0:
            right, right_sign = middle, middle_sign
        else:
            left, left_sign = middle, middle_sign
    return left, right


def digest_row(row: list[int]) -> str:
    payload = ",".join(map(str, row)).encode("ascii")
    return hashlib.sha256(payload).hexdigest()


ROW_TYPES = [()] + [(i,) for i in range(4)] + list(combinations(range(4), 2))


def direct_state_rows(max_n: int) -> list[list[int]]:
    """Independent four-dimensional transfer calculation for small n."""

    states: dict[tuple[int, int, int, int], int] = {(0, 0, 0, 0): 1}
    rows = [[1]]
    for n in range(1, max_n + 1):
        new: dict[tuple[int, int, int, int], int] = {}
        for state, count in states.items():
            for row_type in ROW_TYPES:
                target = list(state)
                for index in row_type:
                    target[index] += 1
                key = tuple(target)
                new[key] = new.get(key, 0) + count
        states = new
        rows.append([states.get((k, k, k, k), 0) for k in range(n // 2 + 1)])
    return rows


def matching_coefficient(n: int, k: int) -> int:
    """Independent edge-multiplicity sum on four groups of k stubs."""

    edges = list(combinations(range(4), 2))
    degrees = [0, 0, 0, 0]
    multiplicities = [0] * len(edges)
    total = 0

    def visit(edge_index: int, edge_count: int, denominator: int) -> None:
        nonlocal total
        if edge_index == len(edges):
            singletons = [k - degree for degree in degrees]
            occupied_rows = 4 * k - edge_count
            empty_rows = n - occupied_rows
            if empty_rows < 0:
                return
            term_denominator = denominator * factorial(empty_rows)
            for singleton_count in singletons:
                term_denominator *= factorial(singleton_count)
            total += factorial(n) // term_denominator
            return

        left, right = edges[edge_index]
        upper = min(k - degrees[left], k - degrees[right])
        for multiplicity in range(upper + 1):
            multiplicities[edge_index] = multiplicity
            degrees[left] += multiplicity
            degrees[right] += multiplicity
            visit(
                edge_index + 1,
                edge_count + multiplicity,
                denominator * factorial(multiplicity),
            )
            degrees[left] -= multiplicity
            degrees[right] -= multiplicity

    visit(0, 0, 1)
    return total


def crosscheck_coefficients(state_max_n: int = 12, matching_max_n: int = 8) -> dict:
    state_rows = direct_state_rows(state_max_n)
    for n in range(state_max_n + 1):
        if coefficients(n) != state_rows[n]:
            raise AssertionError(f"state-DP coefficient mismatch at n={n}")

    for n in range(matching_max_n + 1):
        formula_row = coefficients(n)
        matching_row = [matching_coefficient(n, k) for k in range(n // 2 + 1)]
        if formula_row != matching_row:
            raise AssertionError(f"matching coefficient mismatch at n={n}")

    return {
        "state_dp_checked_through_n": state_max_n,
        "matching_sum_checked_through_n": matching_max_n,
        "status": "pass",
    }


def certify(max_n: int, quiet: bool = False) -> dict:
    if max_n < 3:
        raise ValueError("max_n must be at least 3")

    start = time.monotonic()
    crosscheck = crosscheck_coefficients()
    current_n = 2
    current_poly = coefficients(current_n)
    # P_2(q) = 1 + 6q, whose root is -1/6.
    intervals = [
        refine(current_poly, (Fraction(-1, 5), Fraction(-1, 7)), 20)
    ]
    rows = [
        {
            "n": current_n,
            "degree": len(current_poly) - 1,
            "coefficient_sha256": digest_row(current_poly),
        }
    ]
    extra_refinement_steps = 0

    while current_n < max_n:
        next_n = current_n + 1
        next_poly = coefficients(next_n)
        candidates: list[tuple[Fraction, Fraction]] = []

        for _attempt in range(12):
            candidates.clear()

            # Odd -> even raises the degree by one.  The new leftmost root is
            # to the left of every old root.  Doubling finds an exact finite
            # endpoint with the opposite sign.
            if current_n % 2 == 1:
                far_left = 2 * intervals[0][0]
                while sign_at(next_poly, far_left) == sign_at(
                    next_poly, intervals[0][0]
                ):
                    far_left *= 2
                candidates.append((far_left, intervals[0][0]))

            # One new root must fall into every interior gap.
            candidates.extend(
                (intervals[i][1], intervals[i + 1][0])
                for i in range(len(intervals) - 1)
            )
            # The rightmost new root lies between the old rightmost root and 0.
            candidates.append((intervals[-1][1], Fraction(0)))

            valid = all(
                left < right
                and sign_at(next_poly, left) * sign_at(next_poly, right) < 0
                for left, right in candidates
            )
            if valid:
                break

            # The mathematics may be correct while a broad old bracket crosses
            # a new root.  Tighten all old brackets and try the exact signs again.
            intervals = [refine(current_poly, item, 6) for item in intervals]
            extra_refinement_steps += 6
        else:
            raise AssertionError(f"could not certify transition {current_n}->{next_n}")

        # Four dyadic bisections are usually sufficient for the next transition.
        intervals = [refine(next_poly, item, 4) for item in candidates]
        current_n = next_n
        current_poly = next_poly
        rows.append(
            {
                "n": current_n,
                "degree": len(current_poly) - 1,
                "coefficient_sha256": digest_row(current_poly),
            }
        )
        if not quiet and current_n % 10 == 0:
            elapsed = time.monotonic() - start
            print(
                f"certified through n={current_n} "
                f"(degree {len(current_poly)-1}) in {elapsed:.1f}s",
                flush=True,
            )

    elapsed = time.monotonic() - start
    return {
        "problem": "balanced arrays U(2,4)",
        "max_n": max_n,
        "transitions_certified": max_n - 2,
        "arithmetic": "exact Python integers and fractions",
        "runtime": {
            "python": sys.version,
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "machine": platform.machine(),
        },
        "independent_coefficient_crosscheck": crosscheck,
        "claim": (
            "P_n has distinct negative real roots and P_n, P_(n+1) "
            "strictly interlace for every 2 <= n < max_n"
        ),
        "extra_refinement_steps": extra_refinement_steps,
        "elapsed_seconds": elapsed,
        "rows": rows,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=40)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args()

    receipt = certify(args.max_n, quiet=args.quiet)
    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(
        f"PASS: exact simple negative roots and strict consecutive "
        f"interlacing through n={args.max_n}"
    )


if __name__ == "__main__":
    main()
