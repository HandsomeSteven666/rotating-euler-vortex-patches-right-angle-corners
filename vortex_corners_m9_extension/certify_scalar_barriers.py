#!/usr/bin/env python3
"""Exact-rational certificates for the HTZ scalar barrier conditions.

No third-party packages and no floating-point arithmetic enter any assertion.
All elementary functions are enclosed using rational Taylor series and explicit
remainders. Arithmetic intervals are rounded outwards to a decimal rational
grid after every operation. The analytic identity and tail bound used below
are documented in scalar_barrier_certificate.md.
"""

from fractions import Fraction as Q
import json
from pathlib import Path

DIGITS = 60
SCALE = 10 ** DIGITS
SERIES_TERMS = 256


def floor_grid(x):
    return Q((x.numerator * SCALE) // x.denominator, SCALE)


def ceil_grid(x):
    return -floor_grid(-x)


class IV:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = Q(lo)
        hi = lo if hi is None else Q(hi)
        assert lo <= hi
        self.lo = floor_grid(lo)
        self.hi = ceil_grid(hi)

    @staticmethod
    def cast(x):
        return x if isinstance(x, IV) else IV(x)

    def __add__(self, other):
        other = self.cast(other)
        return IV(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return IV(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.cast(other))

    def __rsub__(self, other):
        return self.cast(other) - self

    def __mul__(self, other):
        other = self.cast(other)
        products = [self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi]
        return IV(min(products), max(products))

    __rmul__ = __mul__

    def reciprocal(self):
        assert self.lo > 0 or self.hi < 0
        return IV(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        return self * self.cast(other).reciprocal()

    def __rtruediv__(self, other):
        return self.cast(other) / self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        ans = IV(1)
        base = self
        while n:
            if n % 2:
                ans = ans * base
            n //= 2
            if n:
                base = base * base
        return ans


def exp_neg_rational(x, n_even=160):
    """For x>=0, the odd/even Taylor polynomials bracket exp(-x).

    Taylor's integral (or Lagrange) remainder gives the sign even when the
    first few absolute terms are not decreasing. We use S_(n-1) <= exp(-x)
    <= S_n for an even n, with exact rational coefficients.
    """
    x = Q(x)
    assert x >= 0 and n_even % 2 == 0
    term = Q(1)
    total = Q(1)
    lower = None
    for k in range(1, n_even + 1):
        term *= -x / k
        total += term
        if k == n_even - 1:
            lower = total
    assert lower is not None and 0 < lower <= total
    return IV(lower, total)


def log_two(n=80):
    """log(2) = 2 atanh(1/3), with a positive geometric tail bound."""
    z = Q(1, 3)
    partial = sum((2 * z ** (2*k + 1) / (2*k + 1)
                   for k in range(n)), Q(0))
    tail = 2 * z ** (2*n + 1) / ((2*n + 1) * (1 - z*z))
    return IV(partial, partial + tail)


def log_one_plus_at_rational(x, n_even=40):
    """Alternating Taylor enclosure for log(1+x), 0<=x<1."""
    x = Q(x)
    assert 0 <= x < 1 and n_even % 2 == 0
    partial = sum(((-1) ** (k - 1) * x ** k / k
                   for k in range(1, n_even + 1)), Q(0))
    return IV(partial, partial + x ** (n_even + 1)/(n_even + 1))


def log_one_plus(x):
    x = IV.cast(x)
    left = log_one_plus_at_rational(x.lo)
    right = log_one_plus_at_rational(x.hi)
    return IV(left.lo, right.hi)


def minus_log_one_minus_at_rational(x, n=40):
    """-log(1-x) via a positive Taylor series and a geometric tail."""
    x = Q(x)
    assert 0 <= x < 1
    partial = sum((x ** k/k for k in range(1, n + 1)), Q(0))
    tail = x ** (n + 1)/((n + 1)*(1-x))
    return IV(partial, partial + tail)


def minus_log_one_minus(x):
    x = IV.cast(x)
    left = minus_log_one_minus_at_rational(x.lo)
    right = minus_log_one_minus_at_rational(x.hi)
    return IV(left.lo, right.hi)


def decimal_out(x, places=12, upper=False):
    """Decimal formatting with outward rounding, without float conversion."""
    ten = 10 ** places
    num = (x.numerator * ten) // x.denominator
    if upper and Q(num, ten) < x:
        num += 1
    sign = "-" if num < 0 else ""
    a = abs(num)
    return f"{sign}{a // ten}.{a % ten:0{places}d}"


def interval_record(x):
    return {
        "lower": decimal_out(x.lo),
        "upper": decimal_out(x.hi, upper=True),
        "lower_exact": str(x.lo),
        "upper_exact": str(x.hi),
    }


def certify(m, M, N=SERIES_TERMS):
    M = Q(M)
    b = Q(2, m)
    c = b*M
    assert 0 < b < 1 and M > 0 and N >= 2
    E = exp_neg_rational(M)
    q = exp_neg_rational(c)
    L = log_two()
    eta = (1-q)/c
    log_plus = log_one_plus(E)
    minus_log_minus = minus_log_one_minus(E)
    zeta = 2*L + 2*minus_log_minus - (1-q)/b

    # Exact identity for the singular integral: logarithms have been expanded
    # and integrated term by term.  Every combined summand d_k is positive.
    power_E = IV(1)
    S_N = IV(0)
    for k in range(1, N+1):
        power_E = power_E*E
        plus = (1-power_E*q)/(Q(k)*(Q(k)+b))
        minus = (1-power_E/q)/(Q(k)*(Q(k)-b))
        S_N += ((-1)**(k-1))*plus + minus

    # Since 0 < b < 1, 0 < sum_(k>N) d_k < 2/N, by telescoping.
    S = S_N + IV(0, Q(2, N))
    cosh_c = (1/q + q)/2
    sinh_c = (1/q - q)/2
    H = -(c*cosh_c-sinh_c)/(b*b*M) + (2*L/c)*(cosh_c-1) + S/M
    two_log_cosh_half_M = M-2*L+2*log_plus
    I = 2*q*H + (M-M*eta-q*two_log_cosh_half_M)*eta

    # These are the only mathematical claims certified by this program.
    assert zeta.hi < 0, (m, "zeta condition failed")
    assert I.hi < 0, (m, "integral condition failed")
    assert c < Q(3, 2), (m, "upper-barrier smallness failed")
    return {
        "m": m,
        "M": str(M),
        "mu": str(Q(1,m)),
        "2_mu_M": str(c),
        "series_terms": N,
        "series_tail_upper": str(Q(2,N)),
        "zeta_0": interval_record(zeta),
        "I": interval_record(I),
        "certified": True,
    }


def main():
    data = {
        "scope": "HTZ (3.12) and 2*mu*M < 3/2 only; not a vortex-patch existence theorem",
        "arithmetic": "outward-rounded exact rational intervals; Python standard library",
        "decimal_grid_digits": DIGITS,
        "cases": [certify(9, Q(51,10)), certify(10, Q(9,2)), certify(11, Q(21,5))],
    }
    out = Path(__file__).with_name("scalar_barrier_certificate.json")
    out.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    for case in data["cases"]:
        print(f"m={case['m']}, M={case['M']}, 2*mu*M={case['2_mu_M']}")
        for name in ("zeta_0", "I"):
            iv = case[name]
            print(f"  {name}: [{iv['lower']}, {iv['upper']}]")
    print("All exact-rational assertions passed.")


if __name__ == "__main__":
    main()
