"""Exact worst projective return period given the prime powers of a binary modulus."""
from math import gcd, lcm


def local_periods(p, e):
    scale = p**(e-1)
    if p == 2:
        inert = 3 * (1 if e == 1 else 2**max(1, e-2))
        return (2**e, inert)
    return ((p-1)*scale, p**e, (p+1)*scale)


def maximum_period(factors):
    """factors is the supplied canonical prime-power decomposition, not just m."""
    candidates = {1}
    for p, e in factors:
        candidates = {lcm(d, t) for d in candidates for t in local_periods(p, e)}
    return max(candidates)


def rank(a, b, modulus):
    """Direct first return of (0,1) to the scalar line."""
    if modulus < 1 or gcd(a,modulus) != 1:
        raise ValueError("expected positive modulus coprime to a")
    x, y, n = 1 % modulus, b % modulus, 1
    while x:
        x, y = y, (a*x+b*y) % modulus
        n += 1
    return n


def sharp_coefficients(s):
    """Attain period 2m at m=6s for gcd(s,6)=1, with positive coefficients."""
    if s < 1 or gcd(s,6) != 1:
        raise ValueError("expected s positive and coprime to six")
    inverse = pow(6,-1,s)
    return 1+6*((-2*inverse)%s), 1+6*(inverse%s)

