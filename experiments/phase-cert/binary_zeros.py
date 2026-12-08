"""Exact modular zeros of u[n+2] = a*u[n] + b*u[n+1], n >= 0."""
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class Prepared:
    cutoff: int
    mask: int
    good: int
    tail_possible: bool
    state: tuple[int, int]
    coefficients: tuple[int, int]


@dataclass(frozen=True)
class ZeroSet:
    cutoff: int
    mask: int
    # period zero denotes an empty tail. Otherwise residue is an absolute index class.
    period: int
    residue: int

    def contains(self, n: int) -> bool:
        if n < 0:
            raise ValueError("expected a nonnegative index")
        if n < self.cutoff:
            return bool((self.mask >> n) & 1)
        return self.period > 0 and n % self.period == self.residue

    def count(self, start: int, stop: int) -> int:
        """Number of modular zeros in [start, stop)."""
        if not 0 <= start <= stop:
            raise ValueError("expected 0 <= start <= stop")
        left, right = min(self.cutoff, start), min(self.cutoff, stop)
        total = ((self.mask >> left) & ((1 << (right-left))-1)).bit_count()
        left = max(self.cutoff, start)
        if self.period and left < stop:
            total += ((stop-1-self.residue)//self.period
                      - (left-1-self.residue)//self.period)
        return total


def prepare(a: int, b: int, x: int, y: int, modulus: int) -> Prepared:
    """Polynomial-bit-time preprocessing without factoring the modulus."""
    if modulus < 1:
        raise ValueError("expected a positive modulus")
    exponent = modulus.bit_length() - 1
    bad = gcd(modulus, pow(a, exponent, modulus))
    good = modulus // bad
    cutoff = 2 * (bad.bit_length()-1)
    mask = 0
    x, y = x % modulus, y % modulus
    a, b = a % modulus, b % modulus
    for i in range(cutoff):
        if x == 0:
            mask |= 1 << i
        x, y = y, (a*x + b*y) % modulus
    return Prepared(cutoff, mask, good, x % bad == 0,
                    (x % good, y % good), (a % good, b % good))


def finish(data: Prepared) -> ZeroSet:
    """Enumerate one projective orbit on the coprime part, using constant state."""
    if not data.tail_possible:
        return ZeroSet(data.cutoff, data.mask, 0, 0)
    x, y = data.state
    common = gcd(x, y, data.good)
    m = data.good // common
    if m == 1:
        return ZeroSet(data.cutoff, data.mask, 1, 0)
    x, y = x // common, y // common
    start_x, start_y = x, y
    a, b = data.coefficients
    steps = 0
    hit = None
    while True:
        if x == 0:
            hit = steps
        x, y = y, (a*x + b*y) % m
        steps += 1
        if (x*start_y - y*start_x) % m == 0:
            break
    if hit is None:
        return ZeroSet(data.cutoff, data.mask, 0, 0)
    return ZeroSet(data.cutoff, data.mask, steps, (data.cutoff + hit) % steps)


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("a", "b", "x", "y", "modulus"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    result = finish(prepare(**vars(args)))
    print(result)
