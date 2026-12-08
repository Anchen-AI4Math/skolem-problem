"""Audit dyadic branch strides using exact coset-supported exponential sequences."""
from fractions import Fraction
from math import gcd
import json
import os
import platform
from time import perf_counter

from dyadic import minimal, valuation, isolate
from prime_cover import identity, tail_matrix


def event(**fields):
    print("::orx:: " + json.dumps(fields), flush=True)


# Each (m,s,r) contributes 2^(s floor(n/m)) on one coset r mod m.
# Distinct s/m separate the annuli of characteristic roots.
FAMILIES = [
    [(1, 0, 0), (16, 16, 3)],
    [(3, 0, 1), (4, 4, 1), (5, 10, 2)],
    [(3, 1, 0), (4, 3, 1), (5, 6, 2)],
    [(2, 1, 0), (3, 2, 1)],
    [(4, 1, 1), (6, 5, 3), (3, 7, 0)],
    [(2, 0, 0), (3, 3, 1), (7, 14, 3)],
    [(1, 0, 0), (4, 4, 1), (8, 16, 5)],
] + [[(n, 1, n-1)] for n in range(2, 9)]


def original(gates, n):
    return sum(1 << (s*(n//m)) for m, s, r in gates if n % m == r)


def modes(gates, a, step):
    return [(i, m//gcd(m, step)) for i, (m, s, r) in enumerate(gates)
            if (r-a) % gcd(m, step) == 0]


def audit(gates):
    d = sum(m for m, _, _ in gates)
    stats = dict(nodes=0, leaves=0, hankels=0, periods=0, fractional=0,
                 repeated_recursive=0, max_stride=1, max_repeated=0)
    assert len({Fraction(s, m) for m, s, _ in gates}) == len(gates)

    def leaf(step, repeats):
        stats["leaves"] += 1
        stats["max_stride"] = max(stats["max_stride"], step)
        stats["max_repeated"] = max(stats["max_repeated"], repeats)
        assert step <= 32*d**4 * 8**d

    def visit(a, step, scale, previous, repeats):
        stats["nodes"] += 1
        active = modes(gates, a, step)
        k = sum(q for _, q in active)
        if not k:
            leaf(step, repeats)
            return
        layer, qmin = active[0]
        m, s, _ = gates[layer]
        slope = Fraction(s*step, m) - scale
        t = slope.denominator
        assert slope >= 0 and qmin % t == 0
        # Recover a characteristic polynomial independently, from integers.
        # A common constant makes the normalized samples integral.
        exact = k <= 8 and step <= 42
        if exact:
            samples = [original(gates, a+step*j) << (scale*(2*k+d-1-j)) for j in range(2*k+d)]
            coeff, _, _ = minimal(samples, k)
            assert len(coeff) == k
            assert all(samples[j+k] == sum(c*x for c,x in zip(coeff, samples[j:j+k]))
                       for j in range(k+d))
            measured = min(Fraction(valuation(c), k-i) for i,c in enumerate(coeff) if c)
            assert measured == slope
            stats["hankels"] += 1
        stats["fractional"] += int(t > 1)
        for r in range(t):
            ar, st = a + step*r, step*t
            b = scale*t + slope.numerator
            normalized = modes(gates, ar, st)
            if sum(q for _, q in normalized) < k:
                visit(ar, st, b, previous, repeats)
                continue
            h = 2 * normalized[0][1]
            repeated = previous == layer
            if repeated:
                assert (h & (h-1)) == 0 and h <= 4*d
            if exact:
                ys = [original(gates, ar+st*j) << (b*(2*k-1-j)) for j in range(2*k)]
                c, _, _ = minimal(ys, k)
                C = identity(k)[1:] + (c,)
                assert h == 2*tail_matrix(C, 2, 1, c[0] % 2 == 0)[1]
                stats["periods"] += 1
            for z in range(h):
                az, sz = ar + st*z, st*h
                next_rank = sum(q for _, q in modes(gates, az, sz))
                if next_rank == k:
                    leaf(sz, repeats+int(repeated))
                else:
                    if repeated:
                        assert (st & -st) <= 2*d*d
                        stats["repeated_recursive"] += 1
                    visit(az, sz, b*h, layer, repeats+int(repeated))

    visit(0, 1, 0, None, 0)
    assert stats["leaves"] <= stats["max_stride"]
    if d <= 8:
        initial = [original(gates, n) for n in range(2*d)]
        c, v, _ = minimal(initial, d)
        for limit in (0, 5, 31, 72):
            result = isolate(c, v, limit, kernel="samples")
            zeros = {n for n in range(limit+1) if original(gates, n) == 0}
            if result.witness is None:
                assert zeros <= set(result.candidates)
            else:
                assert result.witness in zeros
    return stats


def multiply(a, b, poly, d):
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a >> d:
            a ^= poly
    return out


def power_x(n, poly, d):
    out, x = 1, (2 if d > 1 else 1)
    while n:
        if n & 1:
            out = multiply(out, x, poly, d)
        x = multiply(x, x, poly, d)
        n >>= 1
    return out


def prime_factors(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def primitive(d):
    mask, full = (1 << d)-1, 1 << d
    factors = list(prime_factors(mask))
    poly = next(f for f in range(full+1, 2*full, 2)
                if power_x(mask, f, d) == 1 and
                all(power_x(mask//p, f, d) != 1 for p in factors))
    state, steps, taps = 1, 0, poly & mask
    while True:
        bit = (state & taps).bit_count() % 2
        state = (state >> 1) | (bit << (d-1))
        steps += 1
        if state == 1:
            break
        assert steps < mask
    assert steps == mask
    return dict(degree=d, polynomial=hex(poly), period=steps, stride=2*steps)


def main():
    print(json.dumps(dict(commit=os.getenv("ORX_COMMIT"), python=platform.python_version(),
                          platform=platform.platform(), seed=None)), flush=True)
    event(phase="layers", step=0, of=len(FAMILIES), unit="families")
    rows = []
    for j, gates in enumerate(FAMILIES, 1):
        rows.append(audit(gates))
        print(json.dumps(dict(gates=gates, **rows[-1])), flush=True)
        event(step=j, m={"tested": j})
    assert sum(x["repeated_recursive"] for x in rows) and sum(x["fractional"] for x in rows)
    event(phase="primitive", step=0, of=16, unit="degrees")
    spectra = []
    start = perf_counter()
    for d in range(1,17):
        spectra.append(primitive(d))
        event(step=d, m={"tested": len(rows)+d})
    print(json.dumps(dict(summary=True, families=len(rows), primitive=spectra,
                          primitive_seconds=perf_counter()-start,
                          totals={key:sum(x[key] for x in rows) for key in
                                  ("leaves","nodes","hankels","periods","fractional","repeated_recursive")},
                          max_stride=max(x["max_stride"] for x in rows),
                          max_repeated=max(x["max_repeated"] for x in rows), mismatches=0)))


if __name__ == "__main__":
    main()

