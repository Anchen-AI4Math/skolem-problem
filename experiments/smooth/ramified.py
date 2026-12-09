"""Factorization-free modular phase computation at discriminant primes and at 2."""
from dataclasses import dataclass
from math import gcd
from binary_zeros import ZeroSet, prepare
from phase_cert import T, combine, mul, power, reduced


@dataclass(frozen=True)
class Decomposition:
    # A full answer when known. Otherwise a relative class to intersect with
    # the unresolved odd, coprime-to-discriminant modulus on the reduced state.
    answer: ZeroSet | None
    relative_class: tuple[int, int] | None
    residual: int
    lifts: int
    nonunit_slopes: int


def base_two(alpha, a, b):
    elt = (1, 0)
    hit = None
    for r in range(3):
        if mul(alpha, elt, a, b, 2)[1] == 0:
            hit = r
        elt = mul(elt,T,a,b,2)
        if elt[1] == 0:
            return None if hit is None else (hit, r+1)
    raise ArithmeticError("unexpected order over F2")


def odd_base(alpha, b, h):
    # t = lambda + epsilon with epsilon² = 0 mod h.
    lam = b*pow(2,-1,h) % h
    c, x = alpha
    scalar = (c + lam*x) % h
    if gcd(scalar,h) != 1:
        return None
    return (-lam*x*pow(scalar,-1,h) % h, h)


def lift(a, b, alpha, target, base, initial):
    steps = nonunits = 0
    current = initial
    while current is not None and base < target:
        next_base = gcd(target, base*base)
        width = next_base//base
        if width == 1:
            raise ValueError("base is missing a prime divisor of target")
        phase, order = current
        unit, v = power(T, order, a,b,next_base)
        scalar, z = mul(alpha,power(T,phase,a,b,next_base),a,b,next_base)
        slope = v//base * scalar * pow(unit,-1,width) % width
        offset = z//base
        common = gcd(slope,width)
        steps += 1
        nonunits += common > 1
        if offset % common:
            current = None
        else:
            period = width//common
            digit = (-(offset//common) * pow(slope//common,-1,period)) % period
            current = (phase+digit*order, order*period)
        base = next_base
    return current, steps, nonunits


def decompose(a, b, x, y, modulus):
    data = prepare(a,b,x,y,modulus)
    empty = ZeroSet(data.cutoff,data.mask,0,0)
    if not data.tail_possible:
        return Decomposition(empty,None,1,0,0)
    q, alpha = reduced(data)
    a,b = data.coefficients
    two = q & -q
    odd = q//two
    delta = b*b+4*a
    ramified = gcd(odd,pow(delta,odd.bit_length(),odd))
    residual = odd//ramified
    # A nonunit primitive state can never reach a unit scalar.
    c,v = alpha
    if gcd(c*(c+b*v)-a*v*v,q) != 1:
        return Decomposition(empty,None,residual,0,0)
    current = (0,1)
    steps = nonunits = 0
    if two > 1:
        current,steps,nonunits = lift(a,b,alpha,two,2,base_two(alpha,a,b))
    if current is not None and ramified > 1:
        h = gcd(delta,ramified)
        local,k,f = lift(a,b,alpha,ramified,h,odd_base(alpha,b,h))
        steps += k
        nonunits += f
        current = None if local is None else combine(current,local)
    if current is None:
        answer = empty
    elif residual == 1:
        r,d = current
        answer = ZeroSet(data.cutoff,data.mask,d,(data.cutoff+r)%d)
    else:
        answer = None
    return Decomposition(answer,current,residual,steps,nonunits)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("a","b","x","y","modulus"):
        parser.add_argument(key,type=int)
    print(decompose(**vars(parser.parse_args())))
