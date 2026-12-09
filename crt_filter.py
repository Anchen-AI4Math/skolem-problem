"""Recover the exact modular-zero predicate for the promised Mersenne-product family."""
from math import isqrt, prod


def recover_period(modulus: int) -> int:
    """Return the least index period. Raise ValueError outside the nonempty family."""
    if modulus < 2:
        raise ValueError("expected a product of distinct odd-prime-index Mersenne numbers")
    limit = modulus.bit_length()
    prime = bytearray([1]) * (limit + 1)
    for divisor in range(2, isqrt(limit) + 1):
        if prime[divisor]:
            for multiple in range(divisor * divisor, limit + 1, divisor):
                prime[multiple] = 0
    remainder = modulus
    exponents = []
    for exponent in range(3, limit + 1, 2):
        if prime[exponent]:
            factor = (1 << exponent) - 1
            if remainder % factor == 0:
                remainder //= factor
                exponents.append(exponent)
    if remainder != 1 or not exponents:
        raise ValueError("modulus outside the supported family")
    return prod(exponents)


def is_candidate(index: int, period: int) -> bool:
    """Test an index using the period returned by recover_period."""
    if index < 0 or period < 1:
        raise ValueError("expected a nonnegative index and positive period")
    residue = index % period
    return (residue + 1) * (residue + 2) % period == 0


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int)
    parser.add_argument("index", type=int)
    args = parser.parse_args()
    try:
        period = recover_period(args.modulus)
        print(f"period={period} candidate={is_candidate(args.index, period)}")
    except ValueError as error:
        parser.error(str(error))
