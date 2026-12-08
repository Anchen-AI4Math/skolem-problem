"""CRT modular-zero experiment. CPython stdlib, no input files."""
import json
import math
import os
import platform
import random
import sys
from time import perf_counter_ns

PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
SEED = 20261208


def classes(primes):
    residues = [0]
    period = 1
    for p in primes:
        inverse = pow(period, -1, p)
        residues = [r + period * (((target-r) * inverse) % p)
                    for r in residues for target in (-1, -2)]
        period *= p
    return sorted(residues)


def modular_stream(modulus, count):
    x, y, z = 1, 7, 35
    for _ in range(count):
        yield x % modulus
        x, y, z = y, z, (7*z - 14*y + 8*x) % modulus


def encoded_bytes(items):
    return len(json.dumps(items, separators=(",", ":")).encode("ascii"))


def order_three(primes):
    period = math.prod(primes)
    modulus = math.prod(2**p - 1 for p in primes)
    start = perf_counter_ns()
    residues = classes(primes)
    build_ns = perf_counter_ns() - start
    found = set(residues)
    assert len(found) == 2**len(primes)
    if period <= 200000:
        oracle = {i for i, x in enumerate(modular_stream(modulus, period)) if x == 0}
        assert oracle == found
    probes = random.Random(SEED).sample(range(period), min(period, 128)) if period < sys.maxsize else []
    # randrange handles periods exceeding the platform sequence-length limit.
    if not probes:
        rng = random.Random(SEED)
        probes = [rng.randrange(period) for _ in range(128)]
    for n in residues + probes:
        b = pow(2, n + 1, modulus)
        actual = ((b - 1)*(2*b - 1)) % modulus == 0  # 3 is invertible
        assert actual == (n in found) == all(n % p in (p-1, p-2) for p in primes)
    return dict(r=len(primes), modulus_bits=modulus.bit_length(), period=period,
                classes=len(found), flat_bytes=encoded_bytes(residues),
                factored_bytes=encoded_bytes(primes), build_ns=build_ns,
                scan_terms=period if period <= 200000 else 0, random_queries=len(probes))


def binary_controls():
    checked = 0
    hits = 0
    for q in range(2, 11):
        for a in range(q):
            if math.gcd(a, q) != 1:
                continue
            for b in range(q):
                for x in range(q):
                    for y in range(q):
                        initial = (x, y)
                        state = initial
                        zeros = []
                        length = 0
                        while True:
                            if not state[0]:
                                zeros.append(length)
                            state = (state[1], (a*state[0] + b*state[1]) % q)
                            length += 1
                            if state == initial:
                                break
                            assert length < q*q
                        if zeros:
                            hits += 1
                            gap = length // len(zeros)
                            assert length % len(zeros) == 0
                            assert zeros == list(range(zeros[0] % gap, length, gap))
                        checked += 1
    return dict(binary_orbits=checked, nonempty_orbits=hits)


def emit(**event):
    print("::orx:: " + json.dumps(event), flush=True)


if __name__ == "__main__":
    print(json.dumps(dict(primes=PRIMES, seed=SEED, python=sys.version,
                          platform=platform.platform(), commit=os.getenv("ORX_COMMIT"))))
    emit(phase="binary", step=0, of=1, unit="sweeps")
    controls = binary_controls()
    print(json.dumps(controls))
    emit(step=1, m=controls)
    emit(phase="crt", step=0, of=len(PRIMES), unit="moduli")
    for k in range(1, len(PRIMES)+1):
        row = order_three(PRIMES[:k])
        print(json.dumps(row))
        emit(row="sizes", m=row)
        emit(step=k, m={"classes": row["classes"]})
    print(json.dumps(dict(summary=True, **controls, largest=row)))
