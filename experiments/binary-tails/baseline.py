"""Exhaustive oracle comparison, randomized mixed factors, sharpness and log targets."""
from itertools import product
from math import gcd
import json
import os
import platform
import random
import sys

from binary_zeros import finish, prepare

SEED = 20261208


def check(a, b, x, y, m):
    # Independent oracle: detect the first repeated full state.
    seen = {}
    pattern = []
    state = (x % m, y % m)
    while state not in seen:
        seen[state] = len(pattern)
        pattern.append(state[0] == 0)
        state = (state[1], (a*state[0] + b*state[1]) % m)
    mu = seen[state]
    cycle = len(pattern)-mu
    data = prepare(a, b, x, y, m)
    desc = finish(data)
    if desc.period:
        assert cycle % desc.period == 0
    length = max(mu, desc.cutoff)+cycle
    expected = [pattern[n if n < mu else mu+(n-mu) % cycle] for n in range(length)]
    assert expected == [desc.contains(n) for n in range(length)]
    assert desc.count(0, length) == sum(expected)
    assert desc.count(mu, length) == sum(expected[mu:])
    return bool(desc.period), data.good > 1 and data.good < m


def emit(**event):
    print("::orx:: " + json.dumps(event), flush=True)


if __name__ == "__main__":
    print(json.dumps(dict(seed=SEED, exhaustive_max=12, python=sys.version,
                          platform=platform.platform(), commit=os.getenv("ORX_COMMIT"))))
    cases = singular = mixed = tails = 0
    emit(phase="exhaustive", step=0, of=12, unit="moduli")
    for m in range(1, 13):
        for a, b, x, y in product(range(m), repeat=4):
            tail, split = check(a, b, x, y, m)
            cases += 1
            tails += tail
            mixed += split
            singular += gcd(a,m) != 1
        emit(step=m, m=dict(cases=cases))
    rng = random.Random(SEED)
    random_cases = 0
    emit(phase="mixed", step=0, of=6, unit="moduli")
    for j, m in enumerate([18, 24, 36, 45, 60, 72], 1):
        for _ in range(100):
            a = rng.choice([a for a in range(-m,m) if 1 < prepare(a,0,0,0,m).good < m])
            check(a, *(rng.randrange(-m,m) for _ in range(3)), m)
            random_cases += 1
        emit(step=j, m=dict(random_cases=random_cases))
    emit(phase="families", step=0, of=2, unit="families")
    for e in range(1,129):
        desc = finish(prepare(2,0,0,1,2**e))
        assert desc.cutoff == 2*e and desc.period == 1
        assert not desc.contains(2*e-1) and desc.contains(2*e)
        assert desc.count(0, 2*e+100) == e+100
    emit(step=1)
    log_targets = 0
    for p, g in [(3,2), (5,2), (7,3), (11,2), (17,3), (31,3)]:
        G = g if g % 2 == 0 else g+p
        for j in range(p-1):
            h = pow(g,j,p)
            K = h if h % 2 == 0 else h+p
            desc = finish(prepare(-G,G+1,1-K,G-K,2*p))
            assert desc.period == p-1 and desc.residue == j
            log_targets += 1
    emit(step=2, m=dict(log_targets=log_targets))
    print(json.dumps(dict(summary=True, exhaustive=cases, singular=singular, mixed=mixed,
                          nonempty_tails=tails, random_cases=random_cases,
                          sharp_exponents=128, log_targets=log_targets, mismatches=0)))
