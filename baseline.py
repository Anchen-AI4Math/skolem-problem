"""Cross-check the integral slope transfer, residual characteristic and phase streams."""
from itertools import product
from math import gcd
from statistics import median
from unittest.mock import patch
from time import perf_counter
import json
import os
import platform
import random
import tracemalloc

from dyadic import isolate, minimal, terms
from slope_lattice import residual_characteristic, rows, scaled_phases, slope, v2


def event(**fields):
    print("::orx:: " + json.dumps(fields), flush=True)


def identity(k):
    return [[int(i == j) for j in range(k)] for i in range(k)]


def companion(last):
    return identity(len(last))[1:] + [list(last)]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in a]


def characteristic(a):
    # Faddeev--LeVerrier over the integers, before reducing coefficients mod 2.
    k = len(a)
    b = identity(k)
    coeff = [1]
    for j in range(1,k+1):
        b = multiply(a,b)
        value, rem = divmod(-sum(b[i][i] for i in range(k)), j)
        assert rem == 0
        coeff.append(value)
        for i in range(k):
            b[i][i] += value
    return coeff[::-1]


def direct_phases(a, u, rho):
    k = len(a)
    s,t = rho.as_integer_ratio()
    raw = terms(a,u,2*k*t)
    out = []
    for r in range(t):
        sample = [raw[r+t*j] << (s*(2*k-1-j)) for j in range(2*k)]
        content = gcd(*sample) or 1
        out.append(tuple(x//content for x in sample))
    return out


def audit(a, u, stats):
    rho = slope(a)
    s,t = rho.as_integer_ratio()
    k = len(a)
    normalized = scaled_phases(a,u,rho)
    assert normalized == direct_phases(a,u,rho)
    expected = residual_characteristic(a,rho)
    stable = k - v2(expected)
    assert stable >= 1 and stable % t == 0
    sequence_rows = rows(a,rho)
    old = identity(k)
    for _ in range(t):
        old = multiply(companion(a), old)
    for r in range(t):
        monodromy = identity(k)
        for n in range(r,r+t):
            row = sequence_rows[n % t]
            for j,c in enumerate(a):
                assert row[j] << (s*(n+k)//t - s*(n+j)//t) == c
            monodromy = multiply(companion(row),monodromy)
        for i,j in product(range(k),repeat=2):
            assert monodromy[i][j] << (s+s*(r+i)//t) == old[i][j] << (s*(r+j)//t)
        coeff = characteristic(monodromy)
        assert sum((c % 2) << i for i,c in enumerate(coeff)) == expected
        if k <= 4:
            sol,_,_ = minimal(normalized[r],k)
            kmin = len(sol)
            if kmin == k:
                assert tuple(-x for x in coeff[:-1]) == sol
            elif kmin and all(c % 2 == 0 for c in sol):
                stats["nonempty_unit_loss"] += 1
        stats["phase_checks"] += 1
    if k <= 4 and stats["inputs"] % 7 == 0:
        limit = 40
        found = isolate(a,u,limit,kernel="samples")
        with patch("dyadic.scaled_phases", direct_phases):
            assert isolate(a,u,limit,kernel="samples") == found
        zeros = {i for i,y in enumerate(terms(a,u,limit+1)) if y == 0}
        if found.witness is None:
            assert zeros <= set(found.candidates)
        else:
            assert found.witness in zeros
        stats["isolation_checks"] += 1
    stats["inputs"] += 1
    stats["fractional"] += int(t>1)


def profile(function, coeff, state, rho):
    times = []
    for _ in range(3):
        start = perf_counter()
        phases = function(coeff,state,rho)
        times.append(perf_counter()-start)
        assert all(all(x==1 for x in phase) for phase in phases)
    tracemalloc.start()
    function(coeff,state,rho)
    _,peak = tracemalloc.get_traced_memory()
    tracemalloc.stop()
    return dict(seconds_median=median(times), peak_python_bytes=peak)


def main():
    seed = 20261209
    rng = random.Random(seed)
    stats = dict(inputs=0,phase_checks=0,fractional=0,nonempty_unit_loss=0,isolation_checks=0)
    print(json.dumps(dict(seed=seed,python=platform.python_version(),platform=platform.platform(),
                          commit=os.getenv("ORX_COMMIT"))), flush=True)
    event(phase="exact",step=0,of=4,unit="orders")
    for k in range(1,5):
        for a in product((-4,-2,0,1,4), repeat=k):
            if a[0] == 0:
                continue
            u = tuple(rng.randint(-6,6) for _ in a)
            audit(a,u,stats)
        event(step=k,m={"tested":stats["inputs"]})
    event(phase="structured",step=0,of=6,unit="orders")
    audit((-4,2,2),(2,2,6),stats)
    loss = scaled_phases((-4,2,2),(2,2,6),slope((-4,2,2)))
    assert [minimal(x,3)[0] for x in loss] == [(-2,3),(2,)]
    for k in range(3,9):
        for run in range(10):
            t = rng.randrange(2,k+1)
            s = t+1
            # Make index k-t tight, give other terms at least the prescribed valuation.
            a = [rng.choice((-3,-1,1,3)) << ((s*(k-i)+t-1)//t+rng.randrange(3)) for i in range(k)]
            a[k-t] = 3 << s
            u = tuple(rng.randrange(-8,9) << (s*i//t) for i in range(k))
            audit(a,u,stats)
        event(step=k-2,m={"tested":stats["inputs"]})
    event(phase="heights",step=0,of=4,unit="heights")
    memory = []
    for j,s in enumerate((1,127,1021,8191),1):
        d = 11
        a = (1 << s,) + (0,)*(d-1)
        u = tuple(1 << (s*i//d) for i in range(d))
        rho = slope(a)
        assert rho.denominator == d
        memory.append(dict(s=s, sliding=profile(scaled_phases,a,u,rho),
                           old=profile(direct_phases,a,u,rho)))
        event(step=j,m={"tested":stats["inputs"]+j})
    print(json.dumps(dict(summary=True, checks=stats, explicit_loss=[[-2,3],[2]],
                          heights=memory,mismatches=0)),flush=True)


if __name__ == "__main__":
    main()
