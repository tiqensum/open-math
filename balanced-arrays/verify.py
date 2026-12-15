"""Replay the finite certificate and cross-check every coefficient."""
import functools
import json
from pathlib import Path
from research_next import certify_original_interlacing_scale as certificate
from research_compute import generate_and_certify as direct

exact_sign = certificate.sign_at

def bounded_sign(poly, x):
    # Enclose 2^256 P(x) in an integer interval. Since x <= 0,
    # multiplying reverses endpoints. Fall back to exact rational
    # evaluation whenever the interval still contains zero.
    a, b = x.numerator, x.denominator
    assert a <= 0 and b > 0
    lo = hi = poly[-1] << 256
    for v in reversed(poly[:-1]):
        lo, hi = (v << 256) + hi*a//b, (v << 256) - ((-lo*a)//b)
    return 1 if lo > 0 else -1 if hi < 0 else exact_sign(poly, x)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled")
    certificate.sign_at = bounded_sign
    expected = json.loads(Path(__file__).with_name("expected.json").read_text())
    result = certificate.certify(180, quiet=True)
    for key, value in expected.items():
        assert result[key] == value, key
    direct.choose = functools.cache(direct.choose)
    rows = certificate.recurrence_rows(180)
    for n, row in enumerate(rows):
        assert row == direct.coefficients(n), n
    print("PASS", result["transitions_certified"], "transitions,", sum(map(len, rows)), "coefficients")
