#!/usr/bin/env python3
"""Scaled exact interlacing certificate for the original polynomials P_n.

The root certificate is the rational sign-bracket induction used by
``research_compute/generate_and_certify.py``.  Coefficient rows are generated
in O(N^2) arithmetic operations from the proved nonsingular recurrence,
with the capacity boundary supplied by its exact three-multinomial moment
recurrence.  No floating-point value participates in the certificate.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import sys
import time
from fractions import Fraction
from math import comb
from pathlib import Path


WORKSPACE = Path(__file__).resolve().parents[1]
if str(WORKSPACE) not in sys.path:
    sys.path.insert(0, str(WORKSPACE))


def digest_row(row: list[int]) -> str:
    return hashlib.sha256(",".join(map(str, row)).encode("ascii")).hexdigest()


def boundary_moments(limit: int) -> list[int]:
    """b_k=sum_{a+b+c=k} multinomial(k;a,b,c)^2, exactly.

    These satisfy
      k^2 b_k=(10k^2-10k+3)b_(k-1)-9(k-1)^2b_(k-2).
    """

    if limit == 0:
        return [1]
    out = [1, 3]
    for k in range(2, limit + 1):
        numerator = (10 * k * k - 10 * k + 3) * out[-1]
        numerator -= 9 * (k - 1) ** 2 * out[-2]
        denominator = k * k
        value, remainder = divmod(numerator, denominator)
        assert remainder == 0
        out.append(value)
    return out


def recurrence_rows(max_n: int) -> list[list[int]]:
    """Generate a(n,k) from the once-normalized nonsingular recurrence."""

    boundary = boundary_moments(max_n // 2)
    rows: list[list[int]] = []
    for n in range(max_n + 1):
        row = [1]
        for k in range(1, n // 2 + 1):
            h = n - 2 * k
            if h == 0:
                row.append(comb(n, k) * boundary[k])
                continue

            # After clearing binomial denominators in
            # h T(n,k)=(n+k)T(n-1,k)+9hT(n-2,k-1)
            #          -3(n-k-1)T(n-3,k-1),
            # this is an integer exact division.
            a1 = rows[n - 1][k] if k < len(rows[n - 1]) else 0
            a2 = rows[n - 2][k - 1]
            a3 = rows[n - 3][k - 1] if n >= 3 else 0
            numerator = n * k * (n + k) * a1
            numerator += 9 * h * n * (n - 1) * a2
            numerator -= 3 * n * (n - 1) * (n - 2) * a3
            denominator = h * k * (n - k)
            value, remainder = divmod(numerator, denominator)
            assert remainder == 0, (n, k, remainder)
            row.append(value)
        rows.append(row)
    return rows


def sign_at(poly: list[int], x: Fraction) -> int:
    """Exact sign of an integer polynomial at a rational point."""

    numerator, denominator = x.numerator, x.denominator
    value = poly[-1]
    denominator_power = 1
    for coefficient in reversed(poly[:-1]):
        denominator_power *= denominator
        value = value * numerator + coefficient * denominator_power
    return (value > 0) - (value < 0)


def refine(
    poly: list[int],
    interval: tuple[Fraction, Fraction],
    steps: int,
    cache: dict[Fraction, int] | None = None,
) -> tuple[Fraction, Fraction]:
    if cache is None:
        cache = {}

    def cached_sign(x: Fraction) -> int:
        value = cache.get(x)
        if value is None:
            value = sign_at(poly, x)
            cache[x] = value
        return value

    left, right = interval
    left_sign = cached_sign(left)
    right_sign = cached_sign(right)
    if not left < right or left_sign * right_sign >= 0:
        raise AssertionError("input interval does not strictly bracket a root")
    for _ in range(steps):
        middle = (left + right) / 2
        middle_sign = cached_sign(middle)
        if middle_sign == 0:
            epsilon = Fraction(1, 2 * middle.denominator)
            while cached_sign(middle - epsilon) * cached_sign(middle + epsilon) >= 0:
                epsilon /= 2
            return middle - epsilon, middle + epsilon
        if left_sign * middle_sign < 0:
            right, right_sign = middle, middle_sign
        else:
            left, left_sign = middle, middle_sign
    return left, right


def crosscheck(rows: list[list[int]], through: int = 30) -> dict[str, object]:
    """Compare to the independent binomial-sum engine already in the bundle."""

    from research_compute.generate_and_certify import coefficients

    cap = min(through, len(rows) - 1)
    for n in range(cap + 1):
        assert rows[n] == coefficients(n), n
    return {
        "independent_binomial_sum_through_n": cap,
        "boundary_moment_recurrence": (
            "k^2 b_k=(10k^2-10k+3)b_(k-1)-9(k-1)^2 b_(k-2)"
        ),
        "status": "pass",
    }


def certify(
    max_n: int, quiet: bool = False, refine_steps: int = 1
) -> dict[str, object]:
    if max_n < 3:
        raise ValueError("max_n must be at least 3")

    start = time.monotonic()
    rows_all = recurrence_rows(max_n)
    check = crosscheck(rows_all)
    coefficient_seconds = time.monotonic() - start

    current_n = 2
    current_poly = rows_all[current_n]
    intervals = [refine(current_poly, (Fraction(-1, 5), Fraction(-1, 7)), 20)]
    row_receipts = [
        {
            "n": current_n,
            "degree": len(current_poly) - 1,
            "coefficient_sha256": digest_row(current_poly),
        }
    ]
    extra_refinement_steps = 0

    while current_n < max_n:
        next_n = current_n + 1
        next_poly = rows_all[next_n]
        next_cache: dict[Fraction, int] = {}
        current_cache: dict[Fraction, int] = {}

        def next_sign(x: Fraction) -> int:
            value = next_cache.get(x)
            if value is None:
                value = sign_at(next_poly, x)
                next_cache[x] = value
            return value

        for _attempt in range(24):
            candidates: list[tuple[Fraction, Fraction]] = []
            if current_n % 2 == 1:
                far_left = 2 * intervals[0][0]
                while next_sign(far_left) == next_sign(intervals[0][0]):
                    far_left *= 2
                candidates.append((far_left, intervals[0][0]))

            candidates.extend(
                (intervals[i][1], intervals[i + 1][0])
                for i in range(len(intervals) - 1)
            )
            candidates.append((intervals[-1][1], Fraction(0)))

            if all(
                left < right
                and next_sign(left) * next_sign(right) < 0
                for left, right in candidates
            ):
                break

            intervals = [
                refine(current_poly, item, 6, current_cache) for item in intervals
            ]
            extra_refinement_steps += 6
        else:
            raise AssertionError(f"could not certify transition {current_n}->{next_n}")

        intervals = [
            refine(next_poly, item, refine_steps, next_cache) for item in candidates
        ]
        current_n = next_n
        current_poly = next_poly
        row_receipts.append(
            {
                "n": current_n,
                "degree": len(current_poly) - 1,
                "coefficient_sha256": digest_row(current_poly),
            }
        )
        if not quiet and current_n % 10 == 0:
            print(
                f"certified through n={current_n} (degree {len(current_poly)-1}) "
                f"in {time.monotonic()-start:.1f}s",
                flush=True,
            )

    elapsed = time.monotonic() - start
    return {
        "problem": "balanced arrays U(2,4), original P_n",
        "max_n": max_n,
        "transitions_certified": max_n - 2,
        "arithmetic": "exact Python integers and fractions",
        "coefficient_engine": "nonsingular recurrence plus exact boundary moments",
        "coefficient_generation_and_crosscheck_seconds": coefficient_seconds,
        "independent_coefficient_crosscheck": check,
        "claim": (
            "P_n has distinct negative real roots through max_n and P_n, "
            "P_(n+1) strictly interlace for every 2 <= n < max_n"
        ),
        "extra_refinement_steps": extra_refinement_steps,
        "routine_refinement_steps_per_transition": refine_steps,
        "elapsed_seconds": elapsed,
        "runtime": {
            "python": sys.version,
            "implementation": platform.python_implementation(),
            "platform": platform.platform(),
            "machine": platform.machine(),
        },
        "rows": row_receipts,
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--max-n", type=int, default=250)
    parser.add_argument(
        "--receipt",
        type=Path,
        default=Path("research_next/original_interlacing_n250.json"),
    )
    parser.add_argument("--quiet", action="store_true")
    parser.add_argument("--refine-steps", type=int, default=1)
    args = parser.parse_args()
    receipt = certify(
        args.max_n, quiet=args.quiet, refine_steps=args.refine_steps
    )
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(
        "PASS: exact simple negative roots and strict consecutive "
        f"interlacing through n={args.max_n}"
    )


if __name__ == "__main__":
    main()
