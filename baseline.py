"""Bounded scans, chronological coefficients, inclusive 0..4095; stdlib only."""
import json
import os
import platform
import random
import statistics
import sys
import time
import tracemalloc

LIMIT = 4095
SEED = 20261208
MODULUS = 3 * 5 * 7 * 11

def terms(coeff, initial, modulus):
    state = list(initial)
    if modulus:
        state = [x % modulus for x in state]
    for n in range(LIMIT + 1):
        yield state[0]
        value = sum(a * b for a, b in zip(coeff, state))
        state = state[1:] + [value % modulus if modulus else value]

def scan(coeff, initial, modulus):
    return [i for i, x in enumerate(terms(coeff, initial, modulus)) if x == 0]

def measure(coeff, initial, modulus):
    samples = []
    for _ in range(3):
        start = time.perf_counter_ns()
        result = scan(coeff, initial, modulus)
        samples.append(time.perf_counter_ns() - start)
    tracemalloc.start()
    scan(coeff, initial, modulus)
    peak = tracemalloc.get_traced_memory()[1]
    tracemalloc.stop()
    return result, statistics.median(samples), peak

def cases():
    rng = random.Random(SEED)
    yield "linear", [-1, 2], [-2048, -2047]
    yield "periodic", [1, 0], [0, 1]
    yield "primitive_adversary", [1-MODULUS, MODULUS], [2, MODULUS]
    yield "singular", [0, 2], [5, 0]
    for i in range(8):
        yield f"random_{i}", [rng.randint(-3,3) for _ in range(5)], [rng.randint(-9,9) for _ in range(5)]

def report(**event):
    print("::orx:: " + json.dumps(event), flush=True)

if __name__ == "__main__":
    dataset = list(cases())
    print(json.dumps(dict(limit=LIMIT, seed=SEED, modulus=MODULUS, python=sys.version, platform=platform.platform(), commit=os.getenv("ORX_COMMIT"))))
    report(phase="scan", step=0, of=len(dataset), unit="instances")
    totals = [0, 0]
    for i, (name, c, u) in enumerate(dataset, 1):
        zeros, exact_ns, exact_bytes = measure(c, u, None)
        candidates, mod_ns, mod_bytes = measure(c, u, MODULUS)
        if not set(zeros).issubset(candidates):
            raise RuntimeError("lost a zero")
        if name == "primitive_adversary" and (zeros or candidates != list(range(1,LIMIT+1,2))):
            raise RuntimeError("adversarial oracle mismatch")
        if name == "linear" and zeros != [2048]:
            raise RuntimeError("linear oracle mismatch")
        row = dict(case=name, zeros=len(zeros), candidates=len(candidates), exact_ns=exact_ns, mod_ns=mod_ns, exact_bytes=exact_bytes, mod_bytes=mod_bytes)
        print(json.dumps(dict(**row, coeff=c, initial=u)))
        report(row="instances", m=row)
        totals[0] += len(zeros)
        totals[1] += len(candidates)
        report(step=i, m=dict(candidates_total=totals[1]))
    print(json.dumps(dict(summary=True, indices=len(dataset)*(LIMIT+1), zeros=totals[0], candidates=totals[1], missed=0)))
