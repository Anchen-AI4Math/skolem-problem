"""Integer sliding normalization at the least dyadic slope."""
from fractions import Fraction
from math import gcd


def v2(value):
    if not value:
        raise ValueError("valuation requires a nonzero integer")
    return (abs(value) & -abs(value)).bit_length() - 1


def slope(coeff):
    return min(Fraction(v2(c), len(coeff)-i) for i, c in enumerate(coeff) if c)


def rows(coeff, rho):
    """Last rows of the chronological companions for one complete period."""
    s, t = rho.as_integer_ratio()
    k = len(coeff)
    return [tuple(c >> (s*(n+k)//t - s*(n+i)//t) for i, c in enumerate(coeff))
            for n in range(t)]


def scaled_phases(coeff, initial, rho):
    """Return primitive 2k samples in every normalized phase, with positive scaling."""
    k = len(coeff)
    if len(initial) != k or k < 1:
        raise ValueError("expected an equally sized nonempty state and coefficient vector")
    s, t = rho.as_integer_ratio()
    weights = [s*i//t for i in range(k)]
    # Smallest common (possibly negative) shift making the initial state integral.
    common = max((q-v2(u) for q, u in zip(weights, initial) if u), default=0)
    values = [u << (common-q) if common >= q else u >> (q-common)
              for u, q in zip(initial, weights)]
    period = rows(coeff, rho)
    for n in range(2*k*t-k):
        values.append(sum(c*x for c,x in zip(period[n % t], values[n:n+k])))
    phases = []
    for r in range(t):
        sample = values[r::t]
        content = gcd(*sample) or 1
        phases.append(tuple(x//content for x in sample))
    return phases


def carryless(left, right):
    product = 0
    while right:
        if right & 1:
            product ^= left
        left <<= 1
        right >>= 1
    return product


def residual_characteristic(coeff, rho):
    """Bit i gives the coefficient of X^i in the t-step characteristic mod 2."""
    s, t = rho.as_integer_ratio()
    k = len(coeff)
    critical = [i for i,c in enumerate(coeff) if c and t*v2(c) == s*(k-i)]
    bottom = min(critical)
    face = (1 << ((k-bottom)//t)) | sum(1 << ((i-bottom)//t) for i in critical)
    result = 1
    for _ in range(t):
        result = carryless(result, face)
    return result << bottom
