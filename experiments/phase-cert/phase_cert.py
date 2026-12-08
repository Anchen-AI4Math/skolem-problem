"""Verify a compact binary modular-zero description using exact integer arithmetic.
Pair (c,v) represents c+v*t with t^2=a+b*t. Phases are relative to the cutoff.
"""
from math import gcd
from binary_zeros import ZeroSet, prepare


def require(condition):
    if not condition:
        raise ValueError("invalid modular phase certificate")


def factor_check(number, factors, proven):
    remaining = number
    previous = 1
    for p, e in factors:
        require(type(p) is int and type(e) is int and previous < p <= number)
        require(p in proven and 1 <= e <= remaining.bit_length())
        power = p**e
        require(remaining % power == 0)
        remaining //= power
        previous = p
    require(remaining == 1)


def prime_table(nodes):
    proven = set()
    previous = 1
    for p, witness, factors in nodes:
        require(type(p) is int and p > previous and type(witness) is int)
        if p == 2:
            require(witness == 0 and not factors)
        else:
            factor_check(p-1, factors, proven)
            require(1 < witness < p and pow(witness, p-1, p) == 1)
            require(all(pow(witness, (p-1)//ell, p) != 1 for ell, _ in factors))
        proven.add(p)
        previous = p
    return proven


def mul(z, w, a, b, m):
    c, v = z
    s, j = w
    return ((c*s + a*v*j) % m, (c*j + v*s + b*v*j) % m)


def power(z, n, a, b, m):
    result = (1, 0)
    while n:
        if n % 2:
            result = mul(result, z, a, b, m)
        z = mul(z, z, a, b, m)
        n //= 2
    return result


T = (0, 1)


def local_class(a, b, alpha, p, e, order, factors, phase, proven):
    require(type(order) is int and 1 <= order <= p+1)
    factor_check(order, factors, proven)
    require(power(T, order, a, b, p)[1] == 0)
    require(all(power(T, order//ell, a, b, p)[1] != 0 for ell, _ in factors))
    c, v = alpha
    unit = (c*(c+b*v)-a*v*v) % p != 0
    possible = unit and power(alpha, order, a, b, p)[1] == 0
    if not possible:
        require(phase is None)
        return None, "prime_miss"
    require(type(phase) is int and 0 <= phase < order)
    require(mul(alpha, power(T, phase, a, b, p), a, b, p)[1] == 0)
    pk = p
    for _ in range(1, e):
        modulus = pk*p
        u, v = power(T, order, a, b, modulus)
        s, z = mul(alpha, power(T, phase, a, b, modulus), a, b, modulus)
        # Higher powers of pk vanish at this precision. Solve one linear equation.
        slope = (v//pk) * s * pow(u, -1, p) % p
        offset = z//pk
        if slope:
            digit = -offset * pow(slope, -1, p) % p
            phase += digit*order
            order *= p
        elif offset:
            return None, "lift_miss"
        pk = modulus
    return (phase, order), "hit"


def combine(first, second):
    r, d = first
    s, f = second
    h = gcd(d, f)
    if (s-r) % h:
        return None
    modulus = f//h
    digit = ((s-r)//h * pow(d//h, -1, modulus)) % modulus
    return (r + digit*d, d*modulus)


def reduced(data):
    x, y = data.state
    h = gcd(x, y, data.good)
    a, b = data.coefficients
    return data.good//h, (y//h - b*(x//h), x//h)


def verify(data, cert):
    """Pass data obtained from prepare on the input. Return exact ZeroSet and reason."""
    nodes, rows = cert
    empty = ZeroSet(data.cutoff, data.mask, 0, 0)
    if not data.tail_possible:
        require(not nodes and not rows)
        return empty, "singular_miss"
    q, alpha = reduced(data)
    proven = prime_table(nodes)
    factor_check(q, [(p, e) for p,e,*_ in rows], proven)
    combined = (0,1)
    reason = "hit"
    for p,e,d,factors,phase in rows:
        local, status = local_class(*data.coefficients, alpha, p,e,d,factors,phase,proven)
        if combined is None:
            continue
        if local is None:
            combined, reason = None, status
        else:
            combined = combine(combined, local)
            if combined is None:
                reason = "crt_miss"
    if combined is None:
        return empty, reason
    phase, period = combined
    return ZeroSet(data.cutoff, data.mask, period, (phase+data.cutoff) % period), reason
